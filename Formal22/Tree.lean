import Formal22.TreeBranch

/-! One-shore offset theorem for finite trees rooted on the offset shore.
The root boundary is zero. Vertices on the opposite shore use offset zero. -/
namespace Formal22.Rooted

theorem commonBase (t : Tree) : ∃ κ, ∀ a, Weight a → Fits true t a (κ + a) :=
  commonBase_of_branchLaw branchLaw t

theorem properTree (t : Tree) (h : ¬t.singleEdge) : ∃ s, Fits true t 0 s :=
  properTree_of_branchLaw branchLaw t h

end Formal22.Rooted
