import Formal22.TreeTransfer
import Formal22.ForestChoice

/-! Connected components, their finite vertex indices, and transport of actual
edge sums between an induced component and the original simple graph. -/

namespace Formal22.Component

open Formal22.TreeGraph Formal22.Graph

variable {n : Nat} {G : Simple n}

def Reach (G : Simple n) (v u : Fin n) : Prop := Nonempty (Walk G v u)

theorem reach_refl (G : Simple n) (v : Fin n) : Reach G v v := ⟨.nil⟩

private def append {u v z : Fin n} (p : Walk G u v) : Walk G v z → Walk G u z
  | .nil => p
  | .step q y e => .step (append p q) y e

private def reverse {v u : Fin n} : Walk G v u → Walk G u v
  | .nil => .nil
  | .step (u := x) q y e =>
    append (.step (.nil : Walk G y y) x ((G.symm _ _).trans e)) (reverse q)

theorem reach_symm (G : Simple n) {v u : Fin n} (h : Reach G v u) : Reach G u v :=
  h.elim (fun p => ⟨reverse p⟩)

theorem reach_trans (G : Simple n) {v u z : Fin n} (a : Reach G v u) (b : Reach G u z) :
    Reach G v z := a.elim (fun p => b.elim (fun q => ⟨append p q⟩))

theorem reach_closed (G : Simple n) (r : Fin n) :
    ∀ v u, Reach G r v → G.adj v u = true → Reach G r u :=
  fun _ u h e => h.elim (fun p => ⟨.step p u e⟩)

private noncomputable def pick (S : Fin n → Prop) (hex : ∃ v,S v) := Classical.choose hex

noncomputable def repr (G : Simple n) (v : Fin n) : Fin n :=
  pick (Reach G v) ⟨v,reach_refl G v⟩

theorem reach_repr (G : Simple n) (v : Fin n) : Reach G v (repr G v) :=
  Classical.choose_spec (show ∃ u,Reach G v u from ⟨v,reach_refl G v⟩)

theorem repr_eq (G : Simple n) {u v : Fin n} (h : Reach G u v) : repr G u = repr G v := by
  have pred : Reach G u = Reach G v := funext (fun z => propext ⟨
    fun p => reach_trans G (reach_symm G h) p, fun p => reach_trans G h p⟩)
  unfold repr
  congr 1

noncomputable def verts (S : Fin n → Prop) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun u => decide (S u))

@[simp] theorem mem_verts (S : Fin n → Prop) (v : Fin n) : v ∈ verts S ↔ S v := by
  classical
  have mem : v ∈ List.finRange n := List.mem_ofFn.mpr ⟨v,rfl⟩
  simp [verts,mem]

noncomputable def emb (S : Fin n → Prop) (i : Fin (verts S).length) : Fin n := (verts S).get i

theorem emb_mem (S : Fin n → Prop) (i : Fin (verts S).length) : S (emb S i) :=
  (mem_verts S _).mp (List.get_mem _ _)

noncomputable def index (S : Fin n → Prop) (v : Fin n) (hv : S v) : Fin (verts S).length :=
  Classical.choose (List.get_of_mem ((mem_verts S v).mpr hv))

theorem emb_index (S : Fin n → Prop) (v : Fin n) (hv : S v) : emb S (index S v hv) = v :=
  Classical.choose_spec (List.get_of_mem ((mem_verts S v).mpr hv))

theorem emb_injective (S : Fin n → Prop) {i j : Fin (verts S).length}
    (h : emb S i = emb S j) : i = j := by
  classical
  have all : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb lt
    simp only [List.finRange,List.getElem_ofFn]
    intro same
    have val : a = b := congrArg Fin.val same
    omega
  have sub : (verts S).Nodup := all.filter _
  have ne (i j : Fin (verts S).length) (lt : i.val < j.val) : emb S i ≠ emb S j :=
    List.pairwise_iff_getElem.mp sub i.val j.val i.isLt j.isLt lt
  apply Fin.ext
  by_cases lt : i.val < j.val
  · exact (ne i j lt h).elim
  · by_cases gt : j.val < i.val
    · exact (ne j i gt h.symm).elim
    · omega

@[simp] theorem index_emb (S : Fin n → Prop) (i : Fin (verts S).length) :
    index S (emb S i) (emb_mem S i) = i := emb_injective S (emb_index _ _ _)

noncomputable def induced (G : Simple n) (S : Fin n → Prop) : Simple (verts S).length :=
  ⟨fun i j => G.adj (emb S i) (emb S j), fun _ _ => G.symm _ _, fun _ => G.loopless _⟩

private theorem ofFn_get (xs : List α) (f : α → β) :
    List.ofFn (fun i : Fin xs.length => f (xs.get i)) = xs.map f := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.get_eq_getElem]

private theorem ofFn_enum (f : Fin n → Nat) : List.ofFn f = (List.finRange n).map f := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.finRange]

private theorem sum_filter (xs : List α) (test : α → Bool) (f : α → Nat)
    (outside : ∀ x, test x = false → f x = 0) :
    (xs.map f).sum = ((xs.filter test).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : test x
    · simp [hx,outside x hx,ih]
    · simp [hx,ih]

theorem sum_on_closed (G : Simple n) (S : Fin n → Prop)
    (closed : ∀ v u,S v → G.adj v u = true → S u)
    (w : Fin n → Fin n → Nat) (i : Fin (verts S).length) :
    (List.ofFn (fun u => if G.adj (emb S i) u then w (emb S i) u else 0)).sum =
      (List.ofFn (fun j => if (induced G S).adj i j then w (emb S i) (emb S j) else 0)).sum := by
  classical
  let f := fun u => if G.adj (emb S i) u then w (emb S i) u else 0
  change (List.ofFn f).sum = (List.ofFn (fun j => f ((verts S).get j))).sum
  rw [ofFn_get, ofFn_enum f]
  apply sum_filter
  intro x hx
  have absent : ¬ S x := by simpa using hx
  have na : G.adj (emb S i) x ≠ true := fun e => absent (closed _ _ (emb_mem _ _) e)
  simp [f,na]

/-- Reindex a component without losing the original graph's forest hypothesis. -/
theorem induced_forest (G : Simple n) (S : Fin n → Prop)
    (forest : ForestChoice.Forest (fun u v => G.adj u v = true)) :
    ForestChoice.Forest (fun i j => (induced G S).adj i j = true) := by
  intro T core
  apply forest (fun v => ∃ i,T i ∧ emb S i = v)
  constructor
  · obtain ⟨i,ti⟩ := core.1
    exact ⟨emb S i,i,ti,rfl⟩
  · rintro _ ⟨i,ti,rfl⟩
    obtain ⟨j,k,jk,tj,tk,ij,ik⟩ := core.2 i ti
    exact ⟨emb S j,emb S k,fun eq => jk (emb_injective S eq),⟨j,tj,rfl⟩,⟨k,tk,rfl⟩,ij,ik⟩


/-- Restricting a walk to a neighbor-closed set preserves every vertex along it. -/
private theorem stays {S : Fin n → Prop} (closed : ∀ v u,S v → G.adj v u = true → S u)
    {r v : Fin n} (sr : S r) (p : Walk G r v) : S v := by
  induction p with
  | nil => exact sr
  | step q z e ih => exact closed _ z ih e

private noncomputable def restrictWalk {S : Fin n → Prop}
    (closed : ∀ v u,S v → G.adj v u = true → S u) {r : Fin n} (sr : S r)
    {v : Fin n} (p : Walk G r v) :
    Walk (induced G S) (index S r sr) (index S v (stays closed sr p)) := by
  induction p with
  | nil => exact .nil
  | step q z e ih =>
    apply Walk.step ih
    simpa [induced,emb_index] using e

theorem component_connected (G : Simple n) (r : Fin n) :
    ∀ i j, Reach (induced G (Reach G r)) i j := by
  intro i j
  let S := Reach G r
  have path := reach_trans G (reach_symm G (emb_mem S i)) (emb_mem S j)
  obtain ⟨p⟩ := path
  have lifted := restrictWalk (reach_closed G r) (emb_mem S i) p
  refine ⟨?_⟩
  simpa [S] using lifted

private theorem prefixRed {r u v : Fin n} {w : Walk G r u} {e : G.adj u v = true}
    (h : (w.step v e).Reduced) : w.Reduced := by cases h; assumption

private noncomputable def appendReduced {r u v : Fin n} (w : Walk G r u) (hw : w.Reduced)
    (e : G.adj u v = true) : {q : Walk G r v // q.Reduced} := by
  cases w with
  | nil => exact ⟨.step .nil v e, .step .nil (by simp [Walk.previous])⟩
  | @step x q u f =>
    by_cases eq : x=v
    · subst x
      exact ⟨q,prefixRed hw⟩
    · exact ⟨.step (.step q u f) v e,.step hw (by simpa [Walk.previous] using eq)⟩

private noncomputable def reducedWalk {r v : Fin n} (w : Walk G r v) : {q : Walk G r v // q.Reduced} := by
  induction w with
  | nil => exact ⟨.nil,.nil⟩
  | step q z e ih => exact appendReduced ih.val ih.property e

private abbrev Order (G : Simple n) :=
  ForestChoice.OrderOn (fun v u => G.adj v u = true) (fun _ => True)

private theorem bounded_max (xs : List (Fin n)) (f : Fin n → Nat) (a : Fin n) :
    ∃ m : Fin n, f a ≤ f m ∧ ∀ v, v ∈ xs → f v ≤ f m := by
  induction xs generalizing a with
  | nil => exact ⟨a,Nat.le_refl _,fun _ h => by simp at h⟩
  | cons x xs ih =>
    obtain ⟨m,hm,upper⟩ := ih a
    by_cases h : f x ≤ f m
    · exact ⟨m,hm,fun v hv => (List.mem_cons.mp hv).elim (fun eq => eq ▸ h) (upper v)⟩
    · exact ⟨x,by omega,fun v hv => (List.mem_cons.mp hv).elim (fun eq => by subst v; exact Nat.le_refl _)
        (fun ht => by have := upper v ht; omega)⟩

/-- Raising a neighbor of a maximum to a fresh maximum preserves the elimination order. -/
private theorem pivot {r c : Fin n} (o : Order G) (top : ∀ v,o.rank v ≤ o.rank r)
    (edge : G.adj r c = true) :
    ∃ p : Order G, ∀ v, p.rank v ≤ p.rank c := by
  classical
  have rc : r ≠ c := by intro eq; subst c; simp [G.loopless] at edge
  have inj (u v : Fin n) := o.distinct u v trivial trivial
  have cr : o.rank c < o.rank r := by
    have h := top c
    have ne : o.rank c ≠ o.rank r := fun eq => rc (inj c r eq).symm
    omega
  have atC (v : Fin n) (vc : G.adj v c = true) (vr : v ≠ r) : o.rank v < o.rank c := by
    have vne : v ≠ c := by intro eq; subst v; simp [G.loopless] at vc
    have dif : o.rank v ≠ o.rank c := fun eq => vne (inj _ _ eq)
    by_cases h : o.rank c < o.rank v
    · exact (vr (o.later c v r trivial trivial trivial ((G.symm _ _).trans vc)
          ((G.symm _ _).trans edge) h cr)).elim
    · omega
  let f := fun v => if v=c then o.rank r+1 else o.rank v
  have distinct : ∀ u v, f u=f v → u=v := by
    intro u v eq
    by_cases uc : u=c <;> by_cases vc : v=c
    · exact uc.trans vc.symm
    · have q := top v; simp [f,uc,vc] at eq; omega
    · have q := top u; simp [f,uc,vc] at eq; omega
    · exact inj _ _ (by simpa [f,uc,vc] using eq)
  refine ⟨⟨f,fun u v _ _ => distinct u v,?_⟩,?_⟩
  · intro v u w _ _ _ vu vw largerU largerW
    by_cases vc : v=c
    · subst v
      have up := top u
      by_cases uc : u=c <;> simp [f,uc] at largerU <;> omega
    · by_cases vr : v=r
      · have only (t : Fin n) (lt : f v < f t) : t = c := by
          by_cases tc : t=c
          · exact tc
          · have up := top t; simp [f,vc,tc,vr,rc] at lt; omega
        exact (only u largerU).trans (only w largerW).symm
      · have lift (t : Fin n) (e : G.adj v t=true) (lt : f v < f t) : o.rank v < o.rank t := by
          by_cases tc : t=c
          · subst t
            exact atC v e vr
          · simpa [f,vc,tc] using lt
        exact o.later v u w trivial trivial trivial vu vw (lift u vu largerU) (lift w vw largerW)
  · intro v
    have bound := top v
    by_cases vc : v=c <;> simp [f,vc] <;> omega

private theorem rankAt {r : Fin n} (forest : ForestChoice.Forest (fun u v => G.adj u v=true))
    (conn : ∀u v, Reach G u v) : ∃ o : Order G, ∀ v,o.rank v ≤ o.rank r := by
  obtain ⟨o⟩ := ForestChoice.elimination forest (fun _ => True)
  obtain ⟨m,_,upper⟩ := bounded_max (List.finRange n) o.rank r
  have maxAt : ∀ v,o.rank v ≤ o.rank m := fun v => upper v (List.mem_ofFn.mpr ⟨v,rfl⟩)
  obtain ⟨p⟩ := conn m r
  induction p with
  | nil => exact ⟨o,maxAt⟩
  | step q z e ih =>
    obtain ⟨k,hk⟩ := ih (maxAt _)
    exact pivot k hk e

/-- Starting at the largest rank, every step of a reduced walk strictly decreases rank. -/
private theorem descends {r v : Fin n} (o : Order G) (top : ∀ v,o.rank v ≤ o.rank r)
    (w : Walk G r v) (hw : w.Reduced) :
    ∀ u, w.previous = some u → o.rank v < o.rank u := by
  induction hw with
  | nil => simp [Walk.previous]
  | @step x z p e red no ih =>
    intro u eq
    have same : x = u := by simpa [Walk.previous] using eq
    subst u
    have ne : z ≠ x := by intro hz; subst z; simp [G.loopless] at e
    have neq : o.rank z ≠ o.rank x := fun hh => ne (o.distinct _ _ trivial trivial hh)
    cases p with
    | nil => have upper := top z; omega
    | @step y q x prev =>
      have high := ih y rfl
      have dif : y ≠ z := by simpa [Walk.previous] using no
      by_cases reversed : o.rank x < o.rank z
      · exact (dif (o.later x y z trivial trivial trivial ((G.symm _ _).trans prev) e high reversed)).elim
      · omega

private theorem reduced_unique {r v : Fin n} (o : Order G) (top : ∀ v,o.rank v ≤ o.rank r)
    {p : Walk G r v} (hp : p.Reduced) (q : Walk G r v) (hq : q.Reduced) : q = p := by
  induction hp with
  | nil =>
    cases q with
    | nil => rfl
    | @step u q r e =>
      have high := descends o top (.step q r e) hq u rfl
      have upper := top u
      omega
  | @step u v p e hp no ih =>
    cases q with
    | nil =>
      have high := descends o top (.step p _ e) (.step hp no) u rfl
      have upper := top u
      omega
    | @step u' q v e' =>
      have high := descends o top (.step q v e') hq u' rfl
      have high' := descends o top (.step p v e) (.step hp no) u rfl
      have same := o.later v u' u trivial trivial trivial ((G.symm _ _).trans e')
        ((G.symm _ _).trans e) high high'
      subst u'
      cases hq with
      | step hq _ => rw [ih q hq]

theorem connected_coreFree_unique {G : Simple n}
    (forest : ForestChoice.Forest (fun u v => G.adj u v = true))
    (connected : ∀u v, Reach G u v) (r : Fin n) : UniqueRoutes G r := by
  obtain ⟨o,top⟩ := rankAt forest connected (r := r)
  intro v
  obtain ⟨p⟩ := connected r v
  let q := reducedWalk p
  exact ⟨q.val,q.property,fun t ht => reduced_unique o top q.property t ht⟩

theorem component_tree (G : Simple n) (r : Fin n)
    (forest : ForestChoice.Forest (fun u v => G.adj u v = true)) :
    IsTree (induced G (Reach G r)) := by
  have member := index (Reach G r) r (reach_refl G r)
  refine ⟨by have := member.isLt; omega, ?_⟩
  exact connected_coreFree_unique (induced_forest G _ forest) (component_connected G r)

end Formal22.Component
