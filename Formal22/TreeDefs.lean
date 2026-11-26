import Std

/-! A finite rooted tree with alternating shores. The natural label is read as an
offset on the X shore and ignored on the Y shore. Child arities are unbounded. -/
namespace Formal22.Rooted

inductive Tree where
  | node (load degree : Nat) (children : Fin degree → Tree)

def Tree.arity : Tree → Nat
  | .node _ n _ => n

def Tree.singleEdge : Tree → Prop
  | .node _ n cs => n = 1 ∧ ∀ i, (cs i).arity = 0

def Weight (a : Nat) : Prop := a = 1 ∨ a = 2

def total {n : Nat} (w : Fin n → Nat) : Nat := (List.ofFn w).sum

/-- The boundary weight counts at this root; comparison across the boundary is
made by its parent. Each edge has one weight shared by its two endpoint sums. -/
inductive Fits : Bool → Tree → Nat → Nat → Prop where
  | node {side : Bool} {load n a : Nat} {cs : Fin n → Tree}
      (w z : Fin n → Nat)
      (weights : ∀ i, Weight (w i))
      (subtrees : ∀ i, Fits (!side) (cs i) (w i) (z i))
      (edges : ∀ i, z i ≠ (if side then load else 0) + total w + a) :
      Fits side (.node load n cs) a ((if side then load else 0) + total w + a)

theorem fits_iff {side : Bool} {p n a s : Nat} {cs : Fin n → Tree} :
    Fits side (.node p n cs) a s ↔ ∃ w z : Fin n → Nat,
      (∀ i, Weight (w i)) ∧ (∀ i, Fits (!side) (cs i) (w i) (z i)) ∧
      (∀ i, z i ≠ s) ∧ s = (if side then p else 0) + total w + a := by
  constructor
  · rintro ⟨w,z,hw,hz,he⟩
    exact ⟨w,z,hw,hz,he,rfl⟩
  · rintro ⟨w,z,hw,hz,he,rfl⟩
    exact .node w z hw hz he

private theorem total_lower {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 1 ≤ w i) :
    n ≤ total w := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := ih (fun i => w i.succ) (fun i => hw i.succ)
    have h₀ := hw 0
    simp only [total, List.ofFn_succ, List.sum_cons] at h ⊢
    omega

private theorem total_bump {n : Nat} (w : Fin n → Nat) (k : Fin n) :
    total (fun i => if i = k then w i + 1 else w i) = total w + 1 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp [total, List.ofFn_succ, Fin.succ_ne_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · have h := ih (fun i => w i.succ) k'
      simpa [total, List.ofFn_succ, (Fin.succ_ne_zero k').symm, Nat.add_assoc] using congrArg (w 0 + ·) h

/-- A local star state. Child i has total κᵢ plus the weight assigned to its edge. -/
def Branch {n : Nat} (bound : Fin n → Nat) (b s : Nat) : Prop :=
  ∃ w : Fin n → Nat, (∀ i, Weight (w i)) ∧ s = b + total w ∧
    ∀ i, bound i + w i ≠ s

def BranchLaw : Prop :=
  ∀ (n : Nat) (bound : Fin n → Nat), 0 < n →
    (∃ b, Weight b ∧ ∀ t, ∃ s, Branch bound b s ∧ s ≠ t) ∨
    (Branch bound 1 3 ∧ Branch bound 2 6)

private inductive Kind where
  | leaf
  | flex (b : Nat)
  | exceptional
  deriving DecidableEq

private def Kind.weight : Kind → Nat
  | .leaf | .exceptional => 1
  | .flex b => b

private def Supports (t : Tree) : Kind → Prop
  | .leaf => t.arity = 0 ∧ ∀ b, Fits false t b b
  | .flex b => Weight b ∧ ∀ s, ∃ z, Fits false t b z ∧ z ≠ s
  | .exceptional => Fits false t 1 3 ∧ Fits false t 2 6

private def Allowed (root : Bool) (a : Nat) : Prop :=
  if root then a = 0 else Weight a

private theorem chooseAtX {p n : Nat} {cs : Fin n → Tree} (tag : Fin n → Kind)
    (supported : ∀ i, Supports (cs i) (tag i))
    (root : Bool) (leaves : root = true → ∀ i, tag i = .leaf → 2 ≤ n) :
    ∃ w : Fin n → Nat, (∀ i, Weight (w i)) ∧ ∀ a, Allowed root a →
      ∀ i, ∃ z, Fits false (cs i) (w i) z ∧ z ≠ p + total w + a := by
  classical
  let w₀ := fun i => (tag i).weight
  let base := p + total w₀
  have legal : ∀ i, Weight (w₀ i) := by
    intro i
    have h := supported i
    cases he : tag i with
    | leaf => simp [w₀, he, Kind.weight, Weight]
    | flex b => simpa [w₀, he, Kind.weight] using (show Weight b from (he ▸ h).1)
    | exceptional => simp [w₀, he, Kind.weight, Weight]
  have lb : n ≤ base := by
    have hh := total_lower w₀ (fun i => by rcases legal i with h|h <;> omega)
    dsimp [base]
    omega
  have diffLeaf : ∀ i, tag i = .leaf → ∀ a, Allowed root a → 1 < base + a := by
    intro i hi a ha
    have hn := i.isLt
    cases root <;> simp [Allowed, Weight] at ha
    · omega
    · have h := leaves rfl i hi
      omega
  let adjust : Prop := (root = true ∧ base = 3) ∨ (root = false ∧ (base = 1 ∨ base = 2))
  by_cases change : (∃ k, tag k = .exceptional) ∧ adjust
  · obtain ⟨⟨k,hk⟩,trigger⟩ := change
    let w := fun i => if i = k then w₀ i + 1 else w₀ i
    have wk : w₀ k = 1 := by simp [w₀,hk,Kind.weight]
    have up : p + total w = base + 1 := by
      simp [w, total_bump, base, Nat.add_assoc]
    refine ⟨w, ?_, ?_⟩
    · intro i
      by_cases h : i = k
      · subst i; simp [w, wk, Weight]
      · simpa [w,h] using legal i
    · intro a ha i
      have h := supported i
      cases he : tag i with
      | leaf =>
        have hne : i ≠ k := by intro h; subst i; simp [hk] at he
        have wo : w i = 1 := by simp [w,hne,w₀,he,Kind.weight]
        have pos := diffLeaf i he a ha
        refine ⟨1, ?_, by omega⟩
        rw [wo]
        exact (show Supports (cs i) .leaf from he ▸ h).2 1
      | flex b =>
        have hne : i ≠ k := by intro h; subst i; simp [hk] at he
        have wo : w i = b := by simp [w,hne,w₀,he,Kind.weight]
        rw [wo]
        exact (show Supports (cs i) (.flex b) from he ▸ h).2 _
      | exceptional =>
        have ex := (show Supports (cs i) .exceptional from he ▸ h)
        by_cases e : i = k
        · subst i
          have wo : w k = 2 := by simp [w,wk]
          refine ⟨6, wo.symm ▸ ex.2, ?_⟩
          cases root <;> simp [adjust] at trigger <;> simp [Allowed, Weight] at ha <;> omega
        · have two : 2 ≤ n := by
            have hd : i.val ≠ k.val := fun eq => e (Fin.ext eq)
            have hi := i.isLt
            have hj := k.isLt
            omega
          have wo : w i = 1 := by simp [w,e,w₀,he,Kind.weight]
          refine ⟨3, wo.symm ▸ ex.1, ?_⟩
          cases root <;> simp [adjust] at trigger <;> simp [Allowed, Weight] at ha <;> omega
  · refine ⟨w₀, legal, ?_⟩
    intro a ha i
    have h := supported i
    cases he : tag i with
    | leaf =>
      have wo : w₀ i = 1 := by simp [w₀,he,Kind.weight]
      have pos := diffLeaf i he a ha
      exact ⟨1, wo.symm ▸ (show Supports (cs i) .leaf from he ▸ h).2 1, by dsimp [base] at pos; omega⟩
    | flex b =>
      have wo : w₀ i = b := by simp [w₀,he,Kind.weight]
      rw [wo]
      exact (show Supports (cs i) (.flex b) from he ▸ h).2 _
    | exceptional =>
      have wo : w₀ i = 1 := by simp [w₀,he,Kind.weight]
      have no : ¬adjust := fun hh => change ⟨⟨i,he⟩,hh⟩
      refine ⟨3, wo.symm ▸ (show Supports (cs i) .exceptional from he ▸ h).1, ?_⟩
      change 3 ≠ base + a
      cases root <;> simp [adjust] at no <;> simp [Allowed, Weight] at ha <;> omega


private def XInvariant (t : Tree) : Prop :=
  ∃ κ, ∀ a, Weight a → Fits true t a (κ + a)

private theorem leaf_sum_iff {t : Tree} (hleaf : t.arity = 0) {a s : Nat} :
    Fits false t a s ↔ s = a := by
  cases t with
  | node p n cs =>
    change n = 0 at hleaf
    subst n
    constructor
    · intro h
      obtain ⟨w,z,_,_,_,hs⟩ := fits_iff.mp h
      simpa [total] using hs
    · rintro rfl
      refine fits_iff.mpr ⟨Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i),(fun i => Fin.elim0 i),?_⟩
      simp [total]

private theorem assembleX {p n a : Nat} {cs : Fin n → Tree} {w : Fin n → Nat}
    (hw : ∀ i, Weight (w i))
    (hs : ∀ i, ∃ z, Fits false (cs i) (w i) z ∧ z ≠ p + total w + a) :
    Fits true (.node p n cs) a (p + total w + a) := by
  classical
  let z := fun i => Classical.choose (hs i)
  refine fits_iff.mpr ⟨w, z, hw, ?_, ?_, rfl⟩
  · exact fun i => (Classical.choose_spec (hs i)).1
  · exact fun i => (Classical.choose_spec (hs i)).2

private theorem invariants (law : BranchLaw) (t : Tree) :
    XInvariant t ∧ ∃ state, Supports t state := by
  induction t with
  | node p n cs ih =>
    classical
    constructor
    · let tag := fun i => Classical.choose (ih i).2
      have ht : ∀ i, Supports (cs i) (tag i) := fun i => Classical.choose_spec (ih i).2
      obtain ⟨w,hw,hs⟩ := chooseAtX (p := p) tag ht false (by simp)
      exact ⟨p + total w, fun a ha => assembleX hw (hs a ha)⟩
    · by_cases hn : n = 0
      · refine ⟨.leaf, hn, ?_⟩
        exact fun a => (leaf_sum_iff (t := .node p n cs) hn).mpr rfl
      · let bound := fun i => Classical.choose (ih i).1
        have toTree : ∀ {b s}, Branch bound b s → Fits false (.node p n cs) b s := by
          rintro b s ⟨w,hw,hs,hne⟩
          refine fits_iff.mpr ⟨w,fun i => bound i + w i,hw,?_,hne,?_⟩
          · exact fun i => Classical.choose_spec (ih i).1 (w i) (hw i)
          · simpa [Nat.add_comm] using hs
        rcases law n bound (by omega) with ⟨b,hb,choose⟩ | ⟨light,heavy⟩
        · refine ⟨.flex b, hb, ?_⟩
          intro t
          obtain ⟨z,hz,hne⟩ := choose t
          exact ⟨z,toTree hz,hne⟩
        · exact ⟨.exceptional, toTree light, toTree heavy⟩

/-- The same constant at an X root works for both possible parent-edge weights. -/
theorem commonBase_of_branchLaw (law : BranchLaw) (t : Tree) :
    ∃ κ, ∀ a, Weight a → Fits true t a (κ + a) :=
  (invariants law t).1

/-- Structural part of the one-shore theorem, separated from the purely
arithmetic star lemma. The root boundary contributes zero to its incidence sum. -/
theorem properTree_of_branchLaw (law : BranchLaw) (t : Tree) (h : ¬t.singleEdge) :
    ∃ s, Fits true t 0 s := by
  classical
  cases t with
  | node p n cs =>
    let tag := fun i => Classical.choose (invariants law (cs i)).2
    have ht : ∀ i, Supports (cs i) (tag i) :=
      fun i => Classical.choose_spec (invariants law (cs i)).2
    have rootLeaf : ∀ i, tag i = .leaf → 2 ≤ n := by
      intro i hi
      have hi0 := i.isLt
      by_cases hn : 2 ≤ n
      · exact hn
      · have one : n = 1 := by omega
        apply False.elim
        apply h
        refine ⟨one, ?_⟩
        intro j
        have hj0 := j.isLt
        have ji : j = i := Fin.ext (by omega)
        subst j
        exact (show Supports (cs i) .leaf from hi ▸ ht i).1
    obtain ⟨w,hw,hs⟩ := chooseAtX (p := p) tag ht true (fun _ => rootLeaf)
    exact ⟨_, assembleX hw (hs 0 rfl)⟩

/-- On a single edge the common edge weight cancels. -/
theorem singleEdge_iff (p : Nat) (cs : Fin 1 → Tree) (leaf : ∀ i, (cs i).arity = 0) :
    (∃ s, Fits true (.node p 1 cs) 0 s) ↔ 0 < p := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨w,z,_,hz,hne,hs⟩ := fits_iff.mp h
    have hleaf := (leaf_sum_iff (leaf 0)).mp (hz 0)
    have hneq := hne 0
    simp [total,List.ofFn_succ] at hs
    omega
  · intro hp
    let w : Fin 1 → Nat := fun _ => 1
    have hw : total w = 1 := by simp [total,List.ofFn_succ,w]
    refine ⟨_, assembleX (w := w) (fun _ => Or.inl rfl) ?_⟩
    intro i
    exact ⟨1,(leaf_sum_iff (leaf i)).mpr rfl,by omega⟩

end Formal22.Rooted
