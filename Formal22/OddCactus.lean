import Formal22.ClosedBlue

/-! The simple-graph construction in Thomassen–Wu–Zhang, Theorem 5.1.
Start with one green edge. At a green edge attach an alternatingly coloured
path having 4k+1 edges (k ≥ 1); the two end edges of the path are red.
All interior vertices are new. The first attachment makes a cycle of length
2 mod 4. The multigraph operation of adding parallel green edges drops out
for a simple graph. -/
namespace Formal22.OddCactus
open Formal22.BlueComponents

variable {n : Nat}
abbrev Sites (n : Nat) := Fin n → Prop

structure Ear (n : Nat) where
  blocks : Nat
  positive : 0 < blocks
  atIndex : Nat → Fin n
  injective : ∀ i j, i ≤ 4 * blocks + 1 → j ≤ 4 * blocks + 1 →
    atIndex i = atIndex j → i = j

namespace Ear
def len (e : Ear n) := 4 * e.blocks + 1
def sites (e : Ear n) (x : Fin n) := ∃ i, i ≤ e.len ∧ e.atIndex i = x
def edge (e : Ear n) (x y : Fin n) := ∃ i, i < e.len ∧ Pair (e.atIndex i) (e.atIndex (i+1)) x y
def green (e : Ear n) (x y : Fin n) := ∃ i, i < e.len ∧ i % 2 = 1 ∧ Pair (e.atIndex i) (e.atIndex (i+1)) x y
end Ear

/-- The marks remember which attachment edges are green. -/
inductive Built (n : Nat) : Sites n → Rel n → Rel n → Prop where
  | start (a b : Fin n) (distinct : a ≠ b) :
    Built n (fun x => x = a ∨ x = b) (Pair a b) (Pair a b)
  | attach {S : Sites n} {D K : Rel n} (old : Built n S D K) (e : Ear n)
      (left : S (e.atIndex 0)) (right : S (e.atIndex e.len))
      (marked : K (e.atIndex 0) (e.atIndex e.len))
      (fresh : ∀ i, 0 < i → i < e.len → ¬S (e.atIndex i)) :
    Built n (fun x => S x ∨ e.sites x) (fun x y => D x y ∨ e.edge x y)
      (fun x y => K x y ∨ e.green x y)

private theorem pairFlip {a b x y : Fin n} (h : Pair a b x y) : Pair a b y x := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

private theorem walkMap {D E : Rel n} (f : ∀ x y, D x y → E x y)
    {x y} (w : Reach D x y) : Reach E x y := by
  induction w with
  | refl => exact .refl _
  | step _ e ih => exact .step ih (f _ _ e)

private theorem walkTrans {D : Rel n} {x y z} (h : Reach D x y) (k : Reach D y z) :
    Reach D x z := by induction k with | refl => exact h | step _ e ih => exact .step ih e

private theorem walkRev {D : Rel n} (sy : ∀ i j,D i j → D j i) {x y} (w : Reach D x y) :
    Reach D y x := by
  induction w with
  | refl => exact .refl _
  | step _ e ih => exact walkTrans (.step (.refl _) (sy _ _ e)) ih

private def Avoid (D : Rel n) (v : Fin n) (x y : Fin n) := D x y ∧ x ≠ v ∧ y ≠ v

private def Stable (S : Sites n) (D : Rel n) :=
  ∀ v x y, S x → S y → x ≠ v → y ≠ v → Reach (Avoid D v) x y

private theorem insideEdge {S : Sites n} {D K : Rel n} (b : Built n S D K) :
    ∀ x y, D x y → S x ∧ S y := by
  induction b with
  | start a b ne =>
    rintro x y (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
  | attach b e l r m f ih =>
    rintro x y (old|⟨i,hi,pair⟩)
    · exact ⟨Or.inl (ih x y old).1,Or.inl (ih x y old).2⟩
    · rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨Or.inr ⟨i,by omega,rfl⟩, Or.inr ⟨i+1,by omega,rfl⟩⟩
      · exact ⟨Or.inr ⟨i+1,by omega,rfl⟩, Or.inr ⟨i,by omega,rfl⟩⟩

private theorem symmetric {S : Sites n} {D K : Rel n} (b : Built n S D K) :
    ∀ x y, D x y → D y x := by
  induction b with
  | start => exact fun _ _ h => pairFlip h
  | attach _ e _ _ _ _ ih =>
    rintro x y (old|⟨i,hi,pair⟩)
    · exact Or.inl (ih _ _ old)
    · exact Or.inr ⟨i,hi,pairFlip pair⟩

private theorem segment {D : Rel n} (e : Ear n) (v : Fin n) (i j : Nat)
    (ij : i ≤ j) (cap : j ≤ e.len)
    (clear : ∀ k, i ≤ k → k ≤ j → e.atIndex k ≠ v) :
    Reach (Avoid (fun x y => D x y ∨ e.edge x y) v) (e.atIndex i) (e.atIndex j) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact .refl _
  | succ j ih =>
    by_cases stop : i = j+1
    · subst i; exact .refl _
    · have prev := ih (by omega) (by omega) (fun k lo hi => clear k lo (by omega))
      exact .step prev ⟨Or.inr ⟨j,by omega,Or.inl ⟨rfl,rfl⟩⟩,
        clear j (by omega) (by omega), clear (j+1) ij (by omega)⟩

private theorem stable {S : Sites n} {D K : Rel n} (build : Built n S D K) : Stable S D := by
  induction build with
  | start a b ne =>
    rintro v x y (rfl|rfl) (rfl|rfl) hx hy
    · exact .refl _
    · exact .step (.refl _) ⟨Or.inl ⟨rfl,rfl⟩,hx,hy⟩
    · exact .step (.refl _) ⟨Or.inr ⟨rfl,rfl⟩,hx,hy⟩
    · exact .refl _
  | @attach S D K old e left right marked fresh ih =>
    intro v x y hx hy xv yv
    let N : Rel n := fun i j => D i j ∨ e.edge i j
    have rev (i j : Fin n) (h : Avoid N v i j) : Avoid N v j i := by
      refine ⟨?_,h.2.2,h.2.1⟩
      rcases h.1 with oldE | ⟨k,hk,ep⟩
      · exact Or.inl (symmetric old _ _ oldE)
      · exact Or.inr ⟨k,hk,pairFlip ep⟩
    have toOld u (mem : S u ∨ e.sites u) (notV : u ≠ v) :
        ∃ z, S z ∧ z ≠ v ∧ Reach (Avoid N v) u z := by
      rcases mem with prev | ⟨j,bound,rfl⟩
      · exact ⟨u,prev,notV,.refl _⟩
      · by_cases hit : ∃ k, k ≤ j ∧ e.atIndex k = v
        · obtain ⟨k,hk,atV⟩ := hit
          have clear i (lo : j ≤ i) (hi : i ≤ e.len) : e.atIndex i ≠ v := by
            intro eq
            have ik := e.injective i k hi (by change k ≤ e.len; omega) (eq.trans atV.symm)
            have jk : j = k := by omega
            exact notV (jk ▸ atV)
          exact ⟨e.atIndex e.len,right,clear e.len bound (by omega),segment e v j e.len bound (by omega) clear⟩
        · have clear i (_ : 0 ≤ i) (hi : i ≤ j) : e.atIndex i ≠ v := fun eq => hit ⟨i,hi,eq⟩
          exact ⟨e.atIndex 0,left,clear 0 (by omega) (by omega),
            walkRev rev (segment e v 0 j (by omega) bound clear)⟩
    obtain ⟨a,sa,av,wa⟩ := toOld x hx xv
    obtain ⟨b,sb,bv,wb⟩ := toOld y hy yv
    have ab := walkMap (E := Avoid N v) (fun i j h => ⟨Or.inl h.1,h.2⟩) (ih v a b sa sb av bv)
    exact walkTrans wa (walkTrans ab (walkRev rev wb))

private theorem neighborRow {S : Sites n} {D K : Rel n} (old : Built n S D K) (e : Ear n)
    (fresh : ∀ i, 0 < i → i < e.len → ¬ S (e.atIndex i))
    (i : Nat) (pos : 0 < i) (bound : i < e.len) :
    HasTwo (fun x y => D x y ∨ e.edge x y) (e.atIndex i) := by
  refine ⟨e.atIndex (i-1),e.atIndex (i+1),?_,?_⟩
  · intro eq
    have bad := e.injective (i-1) (i+1) (by change i-1 ≤ e.len; omega)
      (by change i+1 ≤ e.len; omega) eq
    omega
  · intro z
    constructor
    · rintro (h|⟨j,hj,pair⟩)
      · exact False.elim (fresh i pos bound (insideEdge old _ _ h).1)
      · rcases pair with ⟨same,rfl⟩|⟨same,rfl⟩
        · have ij := e.injective i j (by change i ≤ e.len; omega) (by change j ≤ e.len; omega) same
          subst j
          exact Or.inr rfl
        · have ij := e.injective i (j+1) (by change i ≤ e.len; omega) (by change j+1 ≤ e.len; omega) same
          exact Or.inl (congrArg e.atIndex (by omega))
    · rintro (rfl|rfl)
      · exact Or.inr ⟨i-1,by omega,Or.inr ⟨congrArg e.atIndex (by omega),rfl⟩⟩
      · exact Or.inr ⟨i,bound,Or.inl ⟨rfl,rfl⟩⟩

private def SingleOrFour (S : Sites n) (D : Rel n) :=
 (∃ a b, S a ∧ D a b ∧ ∀ z,S z → z=a ∨ z=b) ∨
 (∃ l m k r, S m ∧ D l m ∧ D m k ∧ D k r ∧ l≠k ∧ m≠r ∧
    HasTwo D l ∧ HasTwo D m ∧ HasTwo D k ∧ HasTwo D r)

private theorem singleOrFour {S : Sites n} {D K : Rel n} (build : Built n S D K) :
    SingleOrFour S D := by
  cases build with
  | start a b _ => exact Or.inl ⟨a,b,Or.inl rfl,Or.inl ⟨rfl,rfl⟩,fun _ h => h⟩
  | attach old e _ _ _ fresh =>
    have atLeast : 5 ≤ e.len := by have := e.positive; unfold Ear.len; omega
    have nxt (i : Nat) (lt : i < e.len) : e.edge (e.atIndex i) (e.atIndex (i+1)) :=
      ⟨i,lt,Or.inl ⟨rfl,rfl⟩⟩
    have neij {i j : Nat} (hi : i ≤ e.len) (hj : j ≤ e.len) (ne : i ≠ j) : e.atIndex i ≠ e.atIndex j :=
      fun hh => ne (e.injective i j hi hj hh)
    refine Or.inr ⟨e.atIndex 1,e.atIndex 2,e.atIndex 3,e.atIndex 4,
      Or.inr ⟨2,by omega,rfl⟩, Or.inr (nxt 1 (by omega)),Or.inr (nxt 2 (by omega)),Or.inr (nxt 3 (by omega)),
      neij (by omega) (by omega) (by decide),neij (by omega) (by omega) (by decide),?_,?_,?_,?_⟩
    all_goals apply neighborRow old e fresh <;> omega

/-- The simple-graph, componentwise implication of TWZ Theorem 5.1.
The only conclusion postulated here is membership in the authors' explicit
green-edge gluing construction. No parity or vertex-connectivity property is
assumed separately. -/
def Classification (n : Nat) : Prop :=
  ∀ (B : Rel n) (A : Fin n → Prop), (∀ u v, B u v → B v u) → (∀ u, ¬B u u) →
    (∀ u v, B u v → (A u ↔ ¬A v)) → ∀ root, ¬ GoodAt B root →
    ∃ green, Built n (Reach B root) (fun u v => Reach B root u ∧ B u v) green

/-- Convert the source classification into all the hypotheses required by
the manuscript's blue repair. In particular the four vertices lie on the
fresh interior of the last attached ear. -/
theorem structure_of_classification (published : Classification n) : BadBipartiteStructure n := by
  intro B A sym loop cross root bad
  obtain ⟨marks,built⟩ := published B A sym loop cross root bad
  rcases singleOrFour built with single | four
  · obtain ⟨a,b,sa,ab,only⟩ := single
    exact Or.inl ⟨a,b,sa,ab.2,only⟩
  · refine Or.inr ⟨oddShoreOfBad sym loop cross bad, ?_, ?_⟩
    · exact stable built
    · obtain ⟨l,m,k,r,sm,lm,mk,kr,lk,mr,tl,tm,tk,tr⟩ := four
      have extend (v) (mem : Reach B root v)
          (two : HasTwo (fun x y => Reach B root x ∧ B x y) v) : HasTwo B v := by
        rcases two with ⟨a,b,ab,row⟩
        exact ⟨a,b,ab,fun z => by simpa [mem] using row z⟩
      exact ⟨l,m,k,r,sm,lm.2,mk.2,kr.2,lk,mr,extend l lm.1 tl,
        extend m sm tm,extend k kr.1 tk,extend r (.step kr.1 kr.2) tr⟩

end Formal22.OddCactus
