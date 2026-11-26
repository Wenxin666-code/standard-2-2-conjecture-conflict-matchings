import Formal22.RedMatching

/-! Choice of the two shores in the proof of Theorem 1.1.
We use the finite-graph characterization of a forest by the absence of a
nonempty vertex subset all of whose vertices have two distinct neighbors in
the subset. This includes disconnected forests and isolated vertices. -/

namespace Formal22.ForestChoice

open Formal22.Graph

variable {n : Nat} {G : Simple n}

abbrev SetOf (n : Nat) := Fin n → Prop

def Independent (G : Simple n) (X : SetOf n) : Prop :=
  ∀ ⦃u v⦄, X u → X v → G.adj u v ≠ true

def Separate (X Y : SetOf n) : Prop := ∀ ⦃x⦄, X x → ¬ Y x

def cross (G : Simple n) (X Y : SetOf n) (u v : Fin n) : Prop :=
  G.adj u v = true ∧ ((X u ∧ Y v) ∨ (Y u ∧ X v))

def TwoCore (adj : Fin n → Fin n → Prop) (S : SetOf n) : Prop :=
  (∃ u, S u) ∧ ∀ u, S u → ∃ v w, v ≠ w ∧ S v ∧ S w ∧ adj u v ∧ adj u w

def Forest (adj : Fin n → Fin n → Prop) : Prop := ∀ S, ¬ TwoCore adj S

def Active (G : Simple n) (X Y : SetOf n) (v : Fin n) : Prop := ∃ z, cross G X Y v z

def insert (S : SetOf n) (v : Fin n) : SetOf n := fun u => S u ∨ u = v

noncomputable def size : {m : Nat} → SetOf m → Nat := by
  classical
  exact fun {m} =>
    match m with
    | 0 => fun _ => 0
    | k+1 => fun S => (if S 0 then 1 else 0) + size (m := k) (fun i => S i.succ)

private theorem size_succ {k : Nat} (S : SetOf (k+1)) :
    size S = (by classical exact if S 0 then 1 else 0) + size (fun i => S i.succ) := rfl

private theorem size_le (S : SetOf n) : size S ≤ n := by
  classical
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have h := ih (fun i => S i.succ)
    rw [size_succ]
    split <;> omega

private theorem size_insert (S : SetOf n) (v : Fin n) (hv : ¬ S v) :
    size (insert S v) = size S + 1 := by
  classical
  induction n with
  | zero => exact Fin.elim0 v
  | succ n ih =>
    revert hv
    refine Fin.cases ?_ (fun i => ?_) v
    · intro h
      simp only [size_succ]
      simp [insert,h,Fin.succ_ne_zero,Nat.add_comm]
    · intro h
      have hh := ih (fun j => S j.succ) i h
      simp only [size_succ]
      have tail : (fun j : Fin n => insert S i.succ j.succ) =
          insert (fun j : Fin n => S j.succ) i := by funext j; simp [insert]
      rw [tail,hh]
      simp [insert,(Fin.succ_ne_zero i).symm,Nat.add_assoc]

private theorem finiteMax (P : Nat → Prop) (N : Nat) (h : ∃ j, j ≤ N ∧ P j) :
    ∃ j, j ≤ N ∧ P j ∧ ∀ k, k ≤ N → P k → k ≤ j := by
  classical
  induction N with
  | zero =>
    rcases h with ⟨j,hj,hp⟩
    exact ⟨j,hj,hp,fun _ hk _ => by omega⟩
  | succ N ih =>
    by_cases top : P (N+1)
    · exact ⟨N+1,Nat.le_refl _,top,fun _ hk _ => hk⟩
    · have bound {j} (hj : j ≤ N+1) (hp : P j) : j ≤ N := by
        apply Classical.byContradiction
        intro notLe
        have eq : j = N+1 := by omega
        exact top (eq ▸ hp)
      rcases h with ⟨j,hj,hp⟩
      obtain ⟨k,hk,pk,maximal⟩ := ih ⟨j,bound hj hp,hp⟩
      exact ⟨k,by omega,pk,fun z hz pz => maximal z (bound hz pz) pz⟩

private theorem maximize (P : SetOf n → Prop) (hex : ∃ S, P S) :
    ∃ S, P S ∧ ∀ T, P T → size T ≤ size S := by
  let Q := fun m => ∃ S, P S ∧ size S = m
  obtain ⟨Z,pz⟩ := hex
  obtain ⟨m,_,⟨S,ps,ms⟩,maximal⟩ := finiteMax Q n ⟨size Z,size_le Z,Z,pz,rfl⟩
  exact ⟨S,ps,fun T pt => ms ▸ maximal (size T) (size_le T) ⟨T,pt,rfl⟩⟩

def Admissible (G : Simple n) (X Y : SetOf n) : Prop :=
  Separate X Y ∧ Independent G Y ∧ Forest (cross G X Y)

/-- A maximum independent X and a maximum admissible Y. Maximum Y suffices for
the inclusion-maximal choice used in the paper. -/
theorem exists_shores (G : Simple n) :
    ∃ X Y, (Independent G X ∧ ∀ S, Independent G S → size S ≤ size X) ∧
      Admissible G X Y ∧ ∀ Z, Admissible G X Z → size Z ≤ size Y := by
  let empty : SetOf n := fun _ => False
  have indep : Independent G empty := by intro _ _ h; exact h.elim
  obtain ⟨X,ix,mx⟩ := maximize (Independent G) ⟨empty,indep⟩
  have admiss : Admissible G X empty := by
    refine ⟨?_,indep,?_⟩
    · intro _ _ h
      exact h
    · intro S core
      obtain ⟨v,sv⟩ := core.1
      obtain ⟨_,_,_,_,_,adj,_⟩ := core.2 v sv
      rcases adj.2 with ⟨_,h⟩ | ⟨h,_⟩ <;> exact h
  obtain ⟨Y,ay,my⟩ := maximize (Admissible G X) ⟨empty,admiss⟩
  exact ⟨X,Y,⟨ix,mx⟩,ay,my⟩

private theorem independent_insert {S : SetOf n} {u : Fin n} (ind : Independent G S)
    (none : ∀ x, S x → G.adj u x ≠ true) : Independent G (insert S u) := by
  intro x y hx hy
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · exact ind hx hy
  · exact fun e => none x hx ((G.symm _ _).trans e)
  · exact none y hy
  · simp [G.loopless]

theorem maximum_dominates {X : SetOf n} (ix : Independent G X)
    (mx : ∀ S, Independent G S → size S ≤ size X) (v : Fin n) (outside : ¬ X v) :
    ∃ x, X x ∧ G.adj v x = true := by
  classical
  apply Classical.byContradiction
  intro h
  have none x (hx : X x) : G.adj v x ≠ true := fun he => h ⟨x,hx,he⟩
  have key := mx _ (independent_insert ix none)
  rw [size_insert X v outside] at key
  omega

private theorem oldEdge {X Y : SetOf n} {u v z : Fin n} (nv : v ≠ u) (nz : z ≠ u)
    (h : cross G X (insert Y u) v z) : cross G X Y v z := by
  simpa [cross,insert,nv,nz] using h

/-- If adjoining u destroys the forest, a new two-core must contain u.
Its two neighbors at u each retain a second incident edge in the old forest. -/
theorem two_active_of_blocked {X Y : SetOf n} (forest : Forest (cross G X Y))
    (u : Fin n) (outX : ¬ X u) (blocked : ¬ Forest (cross G X (insert Y u))) :
    ∃ x z, x ≠ z ∧ X x ∧ X z ∧ G.adj u x = true ∧ G.adj u z = true ∧
      Active G X Y x ∧ Active G X Y z := by
  classical
  have existsCore : ∃ S, TwoCore (cross G X (insert Y u)) S := by
    apply Classical.byContradiction
    intro h
    exact blocked (fun S hc => h ⟨S,hc⟩)
  obtain ⟨S,core⟩ := existsCore
  have su : S u := by
    apply Classical.byContradiction
    intro absent
    apply forest S
    refine ⟨core.1,?_⟩
    intro v sv
    obtain ⟨x,z,neq,sx,sz,vx,vz⟩ := core.2 v sv
    have other {t} (s : S t) : t ≠ u := fun eq => absent (eq ▸ s)
    exact ⟨x,z,neq,sx,sz,oldEdge (other sv) (other sx) vx,oldEdge (other sv) (other sz) vz⟩
  obtain ⟨x,z,diff,sx,sz,ux,uz⟩ := core.2 u su
  have classify {v} (hv : S v) (adj : cross G X (insert Y u) u v) : X v ∧ Active G X Y v := by
    have nv : v ≠ u := by
      intro eq
      subst v
      simpa [G.loopless] using adj.1
    have xv : X v := adj.2.elim (fun bad => (outX bad.1).elim) And.right
    obtain ⟨a,b,ab,_,_,ha,hb⟩ := core.2 v hv
    by_cases au : a = u
    · exact ⟨xv,b,oldEdge nv (fun bu => ab (au.trans bu.symm)) hb⟩
    · exact ⟨xv,a,oldEdge nv au ha⟩
  have cx := classify sx ux
  have cz := classify sz uz
  exact ⟨x,z,diff,cx.1,cz.1,ux.1,uz.1,cx.2,cz.2⟩

theorem active_blue_neighbor {X Y : SetOf n} (ix : Independent G X)
    (mx : ∀ S, Independent G S → size S ≤ size X)
    (ay : Admissible G X Y) (my : ∀ Z, Admissible G X Z → size Z ≤ size Y)
    (u chosen : Fin n) (outX : ¬ X u) (outY : ¬ Y u) (chosenX : X chosen) :
    ∃ v, v ≠ chosen ∧ (X v ∨ Y v) ∧ G.adj u v = true ∧ Active G X Y v := by
  classical
  by_cases touches : ∃ y, Y y ∧ G.adj u y = true
  · obtain ⟨y,hy,uy⟩ := touches
    have yout : ¬ X y := fun xy => ay.1 xy hy
    obtain ⟨x,hx,yx⟩ := maximum_dominates ix mx y yout
    exact ⟨y,fun eq => yout (eq ▸ chosenX),Or.inr hy,uy,x,yx,Or.inr ⟨hy,hx⟩⟩
  · have none y (hy : Y y) : G.adj u y ≠ true := fun e => touches ⟨y,hy,e⟩
    have sep : Separate X (insert Y u) := by
      intro x xx added
      rcases added with hy | rfl
      · exact ay.1 xx hy
      · exact outX xx
    have blocked : ¬ Forest (cross G X (insert Y u)) := by
      intro f
      have bigger := my (insert Y u) ⟨sep,independent_insert ay.2.1 none,f⟩
      rw [size_insert Y u outY] at bigger
      omega
    obtain ⟨x,z,xz,hx,hz,ux,uz,ax,az⟩ := two_active_of_blocked ay.2.2 u outX blocked
    by_cases eq : x = chosen
    · exact ⟨z,fun ez => xz (eq.trans ez.symm),Or.inl hz,uz,az⟩
    · exact ⟨x,eq,Or.inl hx,ux,ax⟩


theorem subforest {A B : Fin n → Fin n → Prop} (h : ∀ u v,A u v → B u v)
    (f : Forest B) : Forest A := by
  intro S core
  apply f S
  refine ⟨core.1,?_⟩
  intro u su
  obtain ⟨v,w,neq,sv,sw,uv,uw⟩ := core.2 u su
  exact ⟨v,w,neq,sv,sw,h u v uv,h u w uw⟩

/-- An injective ranking in which a vertex has at most one higher neighbor. -/
structure OrderOn (A : Fin n → Fin n → Prop) (S : SetOf n) where
  rank : Fin n → Nat
  distinct : ∀ u v, S u → S v → rank u = rank v → u = v
  later : ∀ v u w, S v → S u → S w → A v u → A v w →
    rank v < rank u → rank v < rank w → u = w

private theorem leaf_in {A : Fin n → Fin n → Prop} (f : Forest A) (S : SetOf n)
    (h : ∃v,S v) : ∃v,S v ∧ ∀ u w, S u → S w → A v u → A v w → u = w := by
  classical
  apply Classical.byContradiction
  intro no
  apply f S
  refine ⟨h,?_⟩
  intro v sv
  apply Classical.byContradiction
  intro noPair
  exact no ⟨v,sv,fun u w su sw uv uw => Classical.byContradiction
    (fun ne => noPair ⟨u,w,ne,su,sw,uv,uw⟩)⟩

theorem elimination {A : Fin n → Fin n → Prop} (f : Forest A) (S : SetOf n) :
    Nonempty (OrderOn A S) := by
  classical
  by_cases existsV : ∃v,S v
  · obtain ⟨x,sx,leaf⟩ := leaf_in f S existsV
    let T := fun v => S v ∧ v ≠ x
    have tail : ¬ T x := fun h => h.2 rfl
    have whole : insert T x = S := by
      funext u
      apply propext
      constructor
      · rintro (a|rfl)
        · exact a.1
        · exact sx
      · intro su
        by_cases ux : u=x
        · exact Or.inr ux
        · exact Or.inl ⟨su,ux⟩
    have dec := size_insert T x tail
    rw [whole] at dec
    obtain ⟨old⟩ := elimination f T
    let rank := fun v => if v=x then 0 else old.rank v + 1
    refine ⟨⟨rank,?_,?_⟩⟩
    · intro u v su sv eq
      by_cases ux : u=x <;> by_cases vx : v=x
      · exact ux.trans vx.symm
      · simp [rank,ux,vx] at eq
      · simp [rank,ux,vx] at eq
      · apply old.distinct u v ⟨su,ux⟩ ⟨sv,vx⟩
        simpa [rank,ux,vx] using eq
    · intro v u w sv su sw vu vw hu hw
      by_cases eq : v=x
      · subst v; exact leaf u w su sw vu vw
      · have un : u ≠ x := by intro ux; simp [rank,ux,eq] at hu
        have wn : w ≠ x := by intro wx; simp [rank,wx,eq] at hw
        exact old.later v u w ⟨sv,eq⟩ ⟨su,un⟩ ⟨sw,wn⟩ vu vw
          (by simpa [rank,eq,un] using hu) (by simpa [rank,eq,wn] using hw)
  · exact ⟨⟨fun _=>0,fun u _ su _ _ => (existsV ⟨u,su⟩).elim,
        fun v _ _ sv _ _ _ _ _ _ => (existsV ⟨v,sv⟩).elim⟩⟩
termination_by size S
decreasing_by change size T < size S; rw [whole] at dec; omega

end Formal22.ForestChoice
