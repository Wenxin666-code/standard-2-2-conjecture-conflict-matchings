import Formal22.TreeDefs
import Formal22.BranchCount

namespace Formal22.Rooted

private theorem relAt {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Aligned R xs ys) (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    R xs[i] ys[i] := by
  induction h generalizing i with
  | nil => simp at hx
  | cons h _ ih =>
    cases i with
    | zero => exact h
    | succ i =>
      exact ih i (by simpa using hx) (by simpa using hy)

private theorem branchOfFeasible {n b j : Nat} (bound : Fin n → Nat)
    (hb : 1 ≤ b) (h : Feasible (List.ofFn bound) b j) : Branch bound b (b+n+j) := by
  obtain ⟨ws,hrel,hwSum⟩ := choices_of_feasible hb h
  have hlen : n = ws.length := by simpa using hrel.length_eq
  let w := fun i : Fin n => ws[i.val]'(by rw [← hlen]; exact i.isLt)
  have ho : List.ofFn w = ws := by
    apply List.ext_getElem
    · simpa using hlen
    · intro i h₁ h₂
      simp [w]
  have hp (i : Fin n) : Weight (w i) ∧ bound i + w i ≠ b+n+j := by
    have h' := relAt hrel i.val (by simp) (by rw [← hlen]; exact i.isLt)
    simpa [w,Weight] using h'
  refine ⟨w, fun i => (hp i).1, ?_, fun i => (hp i).2⟩
  unfold total
  rw [ho, hwSum, List.length_ofFn]
  omega

/-- Every positive-arity Y star has two distinct attainable sums for one fixed
parent weight, or realizes the exceptional diagonal states (1,3) and (2,6). -/
theorem branchLaw : BranchLaw := by
  intro n bound hpos
  let ks := List.ofFn bound
  have len : ks.length = n := by simp [ks]
  have options :
      (∃ b j₁ j₂ : Nat, (b=1 ∨ b=2) ∧ j₁<j₂ ∧ j₂≤ks.length ∧
        Feasible ks b j₁ ∧ Feasible ks b j₂) ∨
      (ks = [3,3] ∧ Feasible ks 1 0 ∧ Feasible ks 2 2) := by
    by_cases small : n ≤ 2
    · exact smallBranches ks (by omega) (by omega)
    · exact Or.inl (branchCount ks (by omega))
  rcases options with ⟨b,j₁,j₂,hb,hj,_,h₁,h₂⟩ | ⟨he,h₁,h₂⟩
  · left
    refine ⟨b,hb,?_⟩
    intro t
    have hposb : 1 ≤ b := by omega
    by_cases h : b+n+j₁ = t
    · exact ⟨_,branchOfFeasible bound hposb h₂, by omega⟩
    · exact ⟨_,branchOfFeasible bound hposb h₁, h⟩
  · right
    have hn : n = 2 := by rw [← len, he]; rfl
    exact ⟨by simpa [hn] using (branchOfFeasible bound (by decide) h₁),
           by simpa [hn] using (branchOfFeasible bound (by decide) h₂)⟩

end Formal22.Rooted
