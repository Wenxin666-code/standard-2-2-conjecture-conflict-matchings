import Formal22.Principal
import Formal22.TotalLevels

/-! Convert increments on vertices and edges back to ordinary total weights. -/
namespace Formal22.Principal
open Graph

private theorem count_as_sum {n} (P : Fin n → Prop) [DecidablePred P] :
    Finite.card P = (List.ofFn (fun i => if P i then 1 else 0)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons]
    have step : Finite.card P = (@ite Nat (P 0) (Classical.propDecidable _) 1 0) +
        Finite.card (fun i : Fin n => P i.succ) := rfl
    rw [step,ih (fun i : Fin n => P i.succ)]
    by_cases first : P 0 <;> simp [first]

/-- Each selected vertex and each selected edge contributes exactly one increment
to its incident total. The choice is transferred to any finite symmetric relation. -/
theorem totalLaw_from_spending
    (make : ∀ {n} (G : Simple n) (b : Fin n → Nat), (∀ u, 0 < b u) →
      ∃ (c : Fin n → Nat) (V : Fin n → Prop) (H : Fin n → Fin n → Prop),
        Total.ScoreLevels G b c ∧ (∀ u v, H u v → H v u) ∧
        (∀ u v, H u v → G.adj u v = true) ∧
        ∀ u, b u + ((@ite Nat (V u) (Classical.propDecidable _) 1 0) + Finite.card (H u)) = c u) :
    TotalWeightingLaw := by
  classical
  intro n E sym loop
  let G : Simple n := ⟨fun u v => decide (E u v), by intro u v; simp [sym u v],
    by intro u; simp [loop u]⟩
  have adj (u v) : G.adj u v = true ↔ E u v := by simp [G]
  let b := fun u => 1 + Finite.card (E u)
  obtain ⟨c,V,H,levels,hs,sub,exactScore⟩ := make G b (by intro u; dsimp [b]; omega)
  let a := fun u => if V u then Weight.two else Weight.one
  let w := fun u v => if H u v then Weight.two else Weight.one
  have sw (u v) : w u v = w v u := by simp [w,show (H u v ↔ H v u) from ⟨hs u v,hs v u⟩]
  have totals (u) : (a u).val + BlueComponents.localSum E w u = c u := by
    have row : BlueComponents.localSum E w u = Finite.card (E u) + Finite.card (H u) := by
      rw [count_as_sum (E u),count_as_sum (H u),← Assembly.ofFn_add]
      unfold BlueComponents.localSum
      apply congrArg (fun f : Fin n → Nat => (List.ofFn f).sum)
      funext v
      by_cases selected : H u v
      · simp [w,selected,(adj u v).mp (sub u v selected),Weight.val]
      · by_cases e : E u v <;> simp [w,selected,e,Weight.val]
    rw [row,← exactScore u]
    by_cases selected : V u <;> simp [b,a,selected,Weight.val] <;> omega
  exact ⟨a,w,sw,fun u v e => by rw [totals,totals]; exact levels.proper u v ((adj u v).mpr e)⟩

end Formal22.Principal
