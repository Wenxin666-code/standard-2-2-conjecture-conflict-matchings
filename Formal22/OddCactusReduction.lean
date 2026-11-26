import Formal22.ClosedBlue
import Formal22.Assembly

/-! An unconditional reduction from the argument of Thomassen–Wu–Zhang.
The structural classification is not an input. A strict local degree extremum
that is not a cut vertex permits a parity construction with one exception. -/
namespace Formal22.OddCactus
open Formal22.BlueComponents

variable {n : Nat}

private theorem lowerDegree (G : Graph.Simple n) (w : Parity.Bits n) (x : Fin n) :
    Parity.degree G x ≤ Parity.weightedDegree G w x := by
  have monotone {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i ≤ g i) :
      (List.ofFn f).sum ≤ (List.ofFn g).sum := by
    induction k with
    | zero => simp
    | succ k ih =>
      have t := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
      have z := h 0
      simp only [List.ofFn_succ,List.sum_cons]; omega
  apply monotone
  intro z
  cases G.adj x z <;> cases w x z <;> decide

private theorem uniformScore (G : Graph.Simple n) (w : Parity.Bits n) (x : Fin n) (light : Bool)
    (fixed : ∀ j, G.adj x j = true → w x j = light) :
    Parity.weightedDegree G w x = (if light then Parity.degree G x else 2 * Parity.degree G x) := by
  let f := fun j => if G.adj x j then 1 else 0
  have twice {k} (g : Fin k → Nat) :
      (List.ofFn (fun j => 2*g j)).sum = 2*(List.ofFn g).sum := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := ih (fun j => g j.succ)
      simp only [List.ofFn_succ,List.sum_cons]
      omega
  cases light with
  | true =>
    unfold Parity.weightedDegree Parity.degree
    simp only [ite_true,Bool.true_eq]
    congr 2; funext j
    cases e : G.adj x j <;> simp [e,fixed j]
  | false =>
    change (List.ofFn (fun j => if G.adj x j then (if w x j then 1 else 2) else 0)).sum =
      2 *(List.ofFn f).sum
    rw [← twice f]
    congr 2; funext j
    cases e : G.adj x j <;> simp [f,e,fixed j]

/-- For a connected bipartite simple graph, a strict local degree minimum or
maximum x whose deletion leaves a connected graph suffices for a proper
weighting. All edges at x can be assigned a common weight on the exceptional
parity branch of the proof. -/
theorem strictExtremum (G : Graph.Simple n) (side : Fin n → Bool) (x : Fin n)
    (cross : ∀ i j, G.adj i j = true → side i ≠ side j)
    (connected : ∀ i, Reach (fun u v => G.adj u v = true) x i)
    (after : ∀ i j, i ≠ x → j ≠ x →
      Parity.Walk (fun u v => G.adj u v = true ∧ u ≠ x ∧ v ≠ x) i j)
    (strict : (∀ j, G.adj x j = true → Parity.degree G x < Parity.degree G j) ∨
              (∀ j, G.adj x j = true → Parity.degree G j < Parity.degree G x)) :
    GoodAt (fun i j => G.adj i j = true) x := by
  classical
  let D : Rel n := fun i j => G.adj i j = true
  have ds : ∀ u v,D u v → D v u := fun u v h => (G.symm v u).trans h
  have dl : ∀ u, ¬ D u u := by intro u; simp [D,G.loopless]
  let low := ∀ j,G.adj x j = true → Parity.degree G x < Parity.degree G j
  let light := decide low
  let init : Parity.Bits n := fun u v => if u=x ∨ v=x then (G.adj u v && light) else false
  have sym : Parity.Symmetric init := by
    intro u v; simp [init,G.symm u v,Bool.or_comm]
  have off u v (h : G.adj u v = false) : init u v = false := by simp [init,h]
  let b := Parity.sumBits (init x)
  let targetSide := fun u => if side u = side x then !b else b
  have alternates u v (e : D u v) : targetSide u ≠ targetSide v := by
    have h := cross u v e
    cases h₁ : side u <;> cases h₂ : side v <;> cases hx : side x <;>
      cases hb : b <;> simp_all [targetSide]
  let A := fun u => targetSide u = true
  have cut u v (e : D u v) : A u ↔ ¬ A v := by
    have h := alternates u v e
    cases hu : targetSide u <;> cases hv : targetSide v <;> simp_all [A]
  apply Classical.byContradiction
  intro bad
  have odd₀ := oddShoreOfBad ds dl cut bad
  have same : shoreMask (fun z => Reach D x z ∧ A z) = targetSide := by
    funext z
    have hz : Reach D x z := connected z
    cases ha : targetSide z <;> simp [shoreMask,A,hz,ha]
  rw [same] at odd₀
  let target := Parity.flipped targetSide x
  have even : Parity.sumBits target = false := Parity.flip_target_even targetSide x odd₀
  have agree : target x = Parity.sumBits (init x) := by
    simp [target,Parity.flipped,targetSide,b]
  have away {v} (hv : v ∈ Parity.disagreements init target) : v ≠ x := by
    intro eq
    subst v
    have h := bne_iff_ne.mp (List.mem_filter.mp hv).2
    exact h agree.symm
  let free := fun u v => G.adj u v = true ∧ u ≠ x ∧ v ≠ x
  have fs : ∀ u v,free u v → free v u := fun u v h => ⟨ds _ _ h.1,h.2.2,h.2.1⟩
  have diag u : init u u = false := off u u (G.loopless u)
  obtain ⟨w,ws,keep,hit⟩ := Parity.realise_weighted_targets G free fs (fun _ _ h => h.1)
      init sym off target (fun i hi j hj => after i j (away hi) (away hj))
      (Parity.disagreements_even init sym diag target even)
  have score := uniformScore G w x light (by
    intro j e
    rw [keep x j (by simp [free])]
    simp [init,e])
  have distinct j (e : D x j) : Parity.weightedDegree G w x ≠ Parity.weightedDegree G w j := by
    by_cases lo : low
    · have lt := lo j e
      have lb := lowerDegree G w j
      simp [light,lo] at score
      omega
    · have lt := (strict.resolve_left lo) j e
      have ub := Parity.degree_bound G w j
      simp [light,lo] at score
      omega
  let weights := fun i j => if w i j then Graph.Weight.one else .two
  have transfer (u) : localSum D weights u = Parity.weightedDegree G w u := by
    unfold localSum Parity.weightedDegree
    congr 2; funext j
    cases he : G.adj u j <;> cases hun : w u j <;> simp [D,weights,he,hun,Graph.Weight.val]
  apply bad
  refine ⟨weights,fun u v => by simp [weights,ws u v],?_⟩
  intro u v _ e eq
  rw [transfer,transfer] at eq
  by_cases ux : u = x
  · exact distinct v (ux ▸ e) (ux ▸ eq)
  by_cases vx : v = x
  · exact distinct u (ds _ _ (vx ▸ e)) (vx ▸ eq.symm)
  have equalTargets := (hit u).symm.trans ((congrArg (fun s : Nat => decide (s%2=1)) eq).trans (hit v))
  exact alternates u v e (by simpa [target,Parity.flipped,ux,vx] using equalTargets)

private theorem reachAppend {m : Nat} {D : Rel m} {u v z} (a : Reach D u v) (b : Reach D v z) :
    Reach D u z := by induction b with | refl => exact a | step _ e ih => exact .step ih e

private theorem reachReverse {m : Nat} {D : Rel m} (sy : ∀ u v,D u v → D v u)
    {u v} (a : Reach D u v) : Reach D v u := by
  induction a with
  | refl => exact .refl _
  | step _ e ih => exact reachAppend (.step (.refl _) (sy _ _ e)) ih

private theorem twoEntries {m : Nat} (f : Fin m → Nat) (i j : Fin m) (ne : i ≠ j) :
    f i + f j ≤ (List.ofFn f).sum := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    revert j
    refine Fin.cases ?_ (fun t => ?_) i
    · intro j
      refine Fin.cases ?_ (fun z _ => ?_) j
      · intro h; exact False.elim (h rfl)
      · have b := Assembly.sum_ge_entry (fun k => f k.succ) z
        simp only [List.ofFn_succ,List.sum_cons]; omega
    · intro j
      refine Fin.cases ?_ (fun z h => ?_) j
      · intro _
        have b := Assembly.sum_ge_entry (fun k => f k.succ) t
        simp only [List.ofFn_succ,List.sum_cons]; omega
      · have h' : t ≠ z := fun eq => h (congrArg Fin.succ eq)
        have b := ih (fun k => f k.succ) t z h'
        dsimp only at b
        simp only [List.ofFn_succ,List.sum_cons]; omega

/-- TWZ 5.1, reduction (1), for a simple connected component: the leaf edge
xy has an additional edge from y. Hence x is not a counterexample vertex. -/
theorem goodWithLeaf (G : Graph.Simple n) (side : Fin n → Bool) (x y z : Fin n)
    (cross : ∀ i j, G.adj i j = true → side i ≠ side j)
    (connected : ∀ i, Reach (fun u v => G.adj u v = true) x i)
    (xy : G.adj x y = true) (leaf : ∀ t, G.adj x t = true → t = y)
    (yz : G.adj y z = true) (distinct : x ≠ z) :
    GoodAt (fun i j => G.adj i j = true) x := by
  classical
  let D := fun i j => G.adj i j = true
  have sy : ∀ u v,D u v → D v u := fun u v e => (G.symm v u).trans e
  have yx : y ≠ x := by intro eq; subst y; simp [G.loopless] at xy
  have after (i j : Fin n) (ix : i ≠ x) (jx : j ≠ x) :
      Parity.Walk (fun u v => G.adj u v = true ∧ u ≠ x ∧ v ≠ x) i j := by
    let proj := fun u => if u=x then y else u
    have deleted {v} (p : Reach D i v) :
        Parity.Walk (fun u v => G.adj u v = true ∧ u ≠ x ∧ v ≠ x) i (proj v) := by
      induction p with
      | refl => simpa [proj,ix] using Parity.Walk.nil i
      | @step u v _ e ih =>
        by_cases ux : u = x
        · subst u; have vy := leaf v e; simpa [proj,vy,yx] using ih
        · by_cases vx : v = x
          · subst v; have uy := leaf u (sy _ _ e); simpa [proj,uy,yx] using ih
          · have old := Parity.Walk.snoc ih (b := proj u) (c := v)
                (show G.adj (proj u) v = true ∧ proj u ≠ x ∧ v ≠ x by simpa [proj,ux] using (show G.adj u v = true ∧ u ≠ x ∧ v ≠ x from ⟨e,ux,vx⟩))
            simpa [proj,vx] using old
    have path := reachAppend (reachReverse sy (connected i)) (connected j)
    simpa [proj,jx] using deleted path
  have one : Parity.degree G x = 1 := by
    unfold Parity.degree
    have row : (fun t => if G.adj x t then 1 else 0) = (fun t => if y=t then 1 else 0) := by
      funext t
      by_cases eq : y=t
      · subst t; simp [xy]
      · have no : G.adj x t ≠ true := fun h => eq (leaf t h).symm
        simp [no,eq]
    rw [row,Assembly.pointSum]
  have two : 2 ≤ Parity.degree G y := by
    have h := twoEntries (fun t => if G.adj y t then 1 else 0) x z distinct
    simpa [sy _ _ xy,yz,Parity.degree,D] using h
  apply strictExtremum G side x cross connected after
  exact Or.inl (fun t h => by rw [leaf t h,one]; omega)

/-- The degree-two exclusion at step (3) of TWZ 5.1 for simple graphs. -/
theorem goodSuspendedTwo (G : Graph.Simple n) (side : Fin n → Bool) (x : Fin n)
    (cross : ∀ i j, G.adj i j = true → side i ≠ side j)
    (connected : ∀ i, Reach (fun u v => G.adj u v = true) x i)
    (after : ∀ i j, i ≠ x → j ≠ x →
      Parity.Walk (fun u v => G.adj u v = true ∧ u ≠ x ∧ v ≠ x) i j)
    (two : Parity.degree G x = 2) (higher : ∀ v,G.adj x v = true → 3 ≤ Parity.degree G v) :
    GoodAt (fun i j => G.adj i j = true) x :=
  strictExtremum G side x cross connected after (Or.inl fun v e => by have := higher v e; omega)

end Formal22.OddCactus
