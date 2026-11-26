import Formal22.BlueComponents

/-! A positive system of implications with two sets of prescribed truth values.
The least closed set containing all required high choices solves the system
precisely when it avoids every forbidden high choice. -/
namespace Formal22.DefectClosure

abbrev Reach {α : Type} (arc : α → α → Prop) := Formal22.BlueComponents.Reach arc

/-- This criterion permits an arbitrary index type, and paths of length zero
detect an index that carries both incompatible requirements. -/
theorem solvable_iff {α : Type} (forceTwo forceOne : α → Prop) (arc : α → α → Prop) :
    (∃ high : α → Prop, (∀ i, forceTwo i → high i) ∧ (∀ i, forceOne i → ¬high i) ∧
      (∀ i j, arc i j → high i → high j)) ↔
    ¬ ∃ i j, forceTwo i ∧ Reach arc i j ∧ forceOne j := by
  constructor
  · rintro ⟨high,need,forbid,closed⟩ ⟨i,j,hi,path,hj⟩
    apply forbid j hj
    clear hj
    induction path with
    | refl => exact need _ hi
    | step _ edge ih => exact closed _ _ edge ih
  · intro clear
    let high := fun j => ∃ i, forceTwo i ∧ Reach arc i j
    refine ⟨high,fun i h => ⟨i,h,.refl i⟩,?_,?_⟩
    · rintro j low ⟨i,hi,path⟩
      exact clear ⟨i,j,hi,path,low⟩
    · rintro i j edge ⟨k,hk,path⟩
      exact ⟨k,hk,.step path edge⟩

/-- A unit difference of original scores produces an implication exactly in
the direction from the smaller original score to the larger one. -/
theorem gap_iff {a b x y : Nat} (hab : a ≠ b) (hx : x=1 ∨ x=2) (hy : y=1 ∨ y=2) :
    a+x ≠ b+y ↔ (b=a+1 → x=2 → y=2) ∧ (a=b+1 → y=2 → x=2) := by omega

/-- With only one shifted endpoint, an equality with the other endpoint
forbids at most one of the two possible increments. -/
theorem outside_iff {a b x : Nat} (hx : x=1 ∨ x=2) :
    a+x ≠ b ↔ (b=a+1 → x=2) ∧ (b=a+2 → x=1) := by omega

end Formal22.DefectClosure
