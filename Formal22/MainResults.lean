import Formal22.Principal
import Formal22.LightPrincipal
import Formal22.LightNormalization
import Formal22.TotalAdapter
import Formal22.TotalStages
import Formal22.ClosedBlue
import Formal22.OddCactus
import Formal22.ForestWeights
import Formal22.InteriorGap

namespace Formal22.Principal
open Assembly Graph

/-- The one-shore forest theorem has no graph-theoretic hypothesis beyond those
in its statement. Transfer the undirected weight witness to the relation interface. -/
theorem forestLaw : ForestLaw := by
  classical
  intro n D X p sym loop acyc cuts zero
  let G : Simple n := ⟨fun x y => decide (D x y), by intro x y; simp [sym x y],
    by intro x; simp [loop x]⟩
  have adj (x y) : (G.adj x y = true) ↔ D x y := by simp [G]
  have f : ForestChoice.Forest (fun x y => G.adj x y = true) := by simpa only [adj] using acyc
  let shore := fun x => decide (X x)
  obtain ⟨w,sw,valid⟩ := ForestWeights.oneShoreForest G f p shore
    (by intro u v e; rcases cuts u v ((adj u v).mp e) with ⟨xu,nv⟩ | ⟨nu,xv⟩ <;> simp_all [shore])
    (by intro x falseSide; apply zero; simpa [shore] using falseSide)
  let wd := fun x y => toWeight (w x y)
  have sums (x) : BlueComponents.localSum D wd x = TreeGraph.Rooting.weightedDegree G w x := by
    unfold BlueComponents.localSum TreeGraph.Rooting.weightedDegree
    apply congrArg (fun f : Fin n → Nat => (List.ofFn f).sum)
    funext y
    by_cases e : D x y
    · have hl := (valid x y trivial ((adj x y).mpr e)).1
      rcases hl with q|q <;> simp [G,wd,toWeight,Weight.val,q,e]
    · simp [G,e]
  refine ⟨wd,fun x y => congrArg toWeight (sw x y),?_⟩
  intro x y hxy eq
  obtain ⟨z,_,only,_⟩ := (valid x y trivial ((adj x y).mpr hxy)).2 (by simpa only [sums] using eq)
  exact ⟨z,fun a ha => (only a ((adj x a).mpr ha)).symm⟩

/-- The structural fact from the classification of connected bipartite graphs
without a proper 1,2 weighting suffices for the entire blue repair. -/
theorem blueLaw_of_structure (twz : ∀ n, BlueComponents.BadBipartiteStructure n) : BlueRepairLaw := by
  classical
  intro n B F U sym loop cross fs fl within active
  have separates (x y) (e : B x y) : ((¬U x) ↔ ¬¬U y) := by
    rcases cross x y e with ⟨ux,ny⟩ | ⟨nx,uy⟩
    · simp [ux,ny]
    · simp [nx,uy]
  have active' (u) (nn : ¬¬U u) : ∃ h t, B u h ∧ F h t := by
    obtain ⟨v,e,z,f⟩ := active _ (Classical.byContradiction nn)
    exact ⟨v,z,e,f⟩
  obtain ⟨E,w,sy,_,sw,sub,allow,good⟩ := BlueComponents.blueRepair B F (fun x => ¬U x)
    (fun x y => (sym x y).mp) loop separates within (fun x y => (fs x y).mp) fl active' (twz n)
  exact ⟨E,w,fun x y => ⟨sy x y,sy y x⟩,sw,sub,allow,good⟩

/-- Paper Theorem 1.1 relative to two named mathematical inputs. Both are
explicit premises, so inspecting the type is as important as auditing the axioms. -/
theorem redMatching_of_literature (dq : TotalWeightingLaw)
    (twz : ∀ n, OddCactus.Classification n) : RedMatchingStatement :=
  redMatching_from_parts dq
    (blueLaw_of_structure (fun n => OddCactus.structure_of_classification (twz n))) forestLaw

/-- The ordinary {1,2} total-weighting input, proved here by the increment
selection argument of Deng and Qiu, specialized to unit increments. -/
theorem totalLaw : TotalWeightingLaw :=
  totalLaw_from_spending (fun G b pos => Total.exactScoreSpending G b pos)

/-- Paper Theorem 1.1 with a single external hypothesis: the bad-to-cactus
direction of Thomassen–Wu–Zhang, Theorem 5.1, for finite simple bipartite graphs. -/
theorem redMatching_of_classification (twz : ∀ n, OddCactus.Classification n) :
    RedMatchingStatement :=
  redMatching_of_literature totalLaw twz

/-- Every conflict can simultaneously be red, light, and disjoint from every
other conflict. The construction works also on isolated edges and triangles. -/
theorem lightRedMatching_of_classification (twz : ∀ n, OddCactus.Classification n) :
    LightRedMatchingStatement := by
  intro n G
  obtain ⟨L,blue,disjoint,cover⟩ := lightOrIsolated_from_parts totalLaw
    (blueLaw_of_structure (fun i => OddCactus.structure_of_classification (twz i))) forestLaw n G
  exact normalize_isolated L blue disjoint cover

end Formal22.Principal
