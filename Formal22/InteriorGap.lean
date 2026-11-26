import Formal22.ForestWeights
import Formal22.Assembly

/-! Fixed red interiors and a free red attachment forest (Proposition 2.3). -/
namespace Formal22.InteriorGap

open Formal22
open _root_.Formal22.TreeGraph.Rooting (weightedDegree)
variable {n : Nat}

def edgeUnion (H T : Graph.Simple n) : Graph.Simple n :=
  ⟨fun u v => H.adj u v || T.adj u v,
    fun u v => by dsimp only; rw [H.symm u v,T.symm u v], fun u => by simp [H.loopless,T.loopless]⟩

def SingleAt (R : Graph.Simple n) (u v : Fin n) : Prop :=
  (∀ t, R.adj u t = true → t = v) ∧ (∀ t, R.adj v t = true → t = u)

/-- Adding one spoke at each exterior vertex preserves the no-two-core
property of the previous red forest. -/
theorem addLeaves_forest (D T : Graph.Simple n) (outside : Fin n → Prop)
    (forest : ForestChoice.Forest (fun u v => D.adj u v = true))
    (leaf : ∀ u, outside u → ∀ y z, T.adj u y = true → T.adj u z = true → y = z)
    (old : ∀ u v, ¬outside u → ¬outside v → T.adj u v = true → D.adj u v = true) :
    ForestChoice.Forest (fun u v => T.adj u v = true) := by
  intro S core
  have inside u (hu : S u) : ¬outside u := by
    intro x
    obtain ⟨y,z,ne,_,_,ey,ez⟩ := core.2 u hu
    exact ne (leaf u x y z ey ez)
  apply forest S
  refine ⟨core.1,?_⟩
  intro u hu
  obtain ⟨y,z,ne,hy,hz,uy,uz⟩ := core.2 u hu
  exact ⟨y,z,ne,hy,hz,old u y (inside u hu) (inside y hy) uy,
    old u z (inside u hu) (inside z hz) uz⟩

private theorem singleSum (T : Graph.Simple n) (w : Fin n → Fin n → Nat) (u y : Fin n)
    (adj : T.adj u y = true) (only : ∀ z, T.adj u z = true → z = y) :
    weightedDegree T w u = w u y := by
  unfold weightedDegree
  have terms : (fun z => if T.adj u z then w u z else 0) =
      (fun z => if y = z then w u y else 0) := by
    funext z
    by_cases eq : y = z
    · subst z; simp [adj]
    · have hz : T.adj u z ≠ true := fun e => eq (only z e).symm
      simp [eq,hz]
  rw [terms, Assembly.pointSum]

/-- The internal weights are preserved literally. Every surviving conflict on T
is an isolated edge of H ∪ T. Every H edge with internal gap at least two is
separated whenever both ends have exactly one attachment in T. -/
theorem fixedInterior (H T : Graph.Simple n) (a : Fin n → Fin n → Nat)
    (disjoint : ∀ u v, H.adj u v = true → T.adj u v ≠ true)
    (sym : ∀ u v, a u v = a v u) (legal : ∀ u v, H.adj u v = true → Rooted.Weight (a u v))
    (forest : ForestChoice.Forest (fun u v => T.adj u v = true))
    (side : Fin n → Bool) (flip : ∀ u v, T.adj u v = true → side v = !(side u))
    (interior : ∀ u v, H.adj u v = true → side u = true)
    (leaf : ∀ u v, H.adj u v = true → ∃ y, T.adj u y = true ∧ ∀ z, T.adj u z = true → z = y) :
    ∃ w : Fin n → Fin n → Nat, (∀ u v, w u v = w v u) ∧
      (∀ u v, (edgeUnion H T).adj u v = true → Rooted.Weight (w u v)) ∧
      (∀ u v, H.adj u v = true → w u v = a u v) ∧
      (∀ u v, T.adj u v = true →
        weightedDegree (edgeUnion H T) w u = weightedDegree (edgeUnion H T) w v →
        SingleAt (edgeUnion H T) u v) ∧
      (∀ u v, H.adj u v = true →
        (weightedDegree H a u + 2 ≤ weightedDegree H a v ∨ weightedDegree H a v + 2 ≤ weightedDegree H a u) →
        weightedDegree (edgeUnion H T) w u ≠ weightedDegree (edgeUnion H T) w v) := by
  let p := weightedDegree H a
  have off (v : Fin n) (s : side v = false) : p v = 0 := by
    have no (u : Fin n) : H.adj v u ≠ true := fun h => by have hh := interior v u h; simp [s] at hh
    change (List.ofFn (fun u => if H.adj v u then a v u else 0)).sum = 0
    simp [no,Assembly.sum_zeros]
  obtain ⟨t,ts,base⟩ := ForestWeights.oneShoreForest T forest p side flip off
  let R := edgeUnion H T
  let w := fun u v => if H.adj u v then a u v else t u v
  have hequal (u v : Fin n) (he : H.adj u v = true) : w u v = a u v := by simp [w,he]
  have deg (u : Fin n) : weightedDegree R w u = p u + weightedDegree T t u := by
    change (List.ofFn (fun v => if R.adj u v then w u v else 0)).sum = _
    have eq : (fun v => if R.adj u v then w u v else 0) =
        (fun v => (if H.adj u v then a u v else 0) + (if T.adj u v then t u v else 0)) := by
      funext v
      cases eh : H.adj u v with
      | true => simp [R,edgeUnion,w,eh,disjoint u v eh]
      | false => simp [R,edgeUnion,w,eh]
    rw [eq,Assembly.ofFn_add]
    rfl
  have leafSource (u v : Fin n) (he : H.adj u v = true) : Rooted.Weight (weightedDegree T t u) := by
    obtain ⟨y,hy,only⟩ := leaf u v he
    rw [singleSum T t u y hy only]
    exact (base u y trivial hy).1
  have vacant (u : Fin n) (zu : p u = 0) (v : Fin n) : H.adj u v ≠ true := by
    intro e
    have h := Assembly.sum_ge_entry (fun j => if H.adj u j then a u j else 0) v
    have hp : a u v ≤ p u := by simpa only [e,ite_true] using h
    rcases legal u v e with ha|ha <;> omega
  refine ⟨w,?_,?_,hequal,?_,?_⟩
  · intro u v
    simp only [w,H.symm u v,sym u v,ts u v]
  · intro u v e
    change (H.adj u v || T.adj u v) = true at e
    cases eh : H.adj u v with
    | true => simpa [w,eh] using legal u v eh
    | false =>
      have et : T.adj u v = true := by simpa [eh] using e
      simpa [w,eh] using (base u v trivial et).1
  · intro u v e same
    change weightedDegree R w u = weightedDegree R w v at same
    obtain ⟨pu,pv,onlyU,onlyV⟩ := (base u v trivial e).2 (by simpa [deg] using same)
    refine ⟨?_,?_⟩
    · intro z ez
      apply onlyU z
      simpa [R,edgeUnion,vacant u pu z] using ez
    · intro z ez
      apply onlyV z
      simpa [R,edgeUnion,vacant v pv z] using ez
  · intro u v edge gap
    change weightedDegree R w u ≠ weightedDegree R w v
    rw [deg,deg]
    change p u + 2 ≤ p v ∨ p v + 2 ≤ p u at gap
    have lu := leafSource u v edge
    have lv := leafSource v u ((H.symm v u).trans edge)
    rcases lu with l|l <;> rcases lv with r|r <;> omega

private theorem attachBlue (R B : Graph.Simple n) (r b : Fin n → Fin n → Nat)
    (apart : ∀ u v, R.adj u v = true → B.adj u v ≠ true)
    (rs : ∀ u v, r u v = r v u) (bs : ∀ u v, b u v = b v u)
    (rl : ∀ u v, R.adj u v = true → Rooted.Weight (r u v))
    (bl : ∀ u v, B.adj u v = true → Rooted.Weight (b u v))
    (rp : ∀ u v, R.adj u v = true → weightedDegree R r u ≠ weightedDegree R r v)
    (bp : ∀ u v, B.adj u v = true → weightedDegree B b u ≠ weightedDegree B b v) :
    ∃ L : Graph.Labelling (edgeUnion R B), Graph.BlueProper L ∧
      (∀ u v, ¬ Graph.Conflict L .red u v) ∧
      (∀ u v, R.adj u v = true → (L.label u v).1 = .red ∧ (L.label u v).2.val = r u v) ∧
      (∀ u v, B.adj u v = true → (L.label u v).1 = .blue ∧ (L.label u v).2.val = b u v) := by
  let G := edgeUnion R B
  let L : Graph.Labelling G := ⟨fun u v => if R.adj u v then (.red, Assembly.toWeight (r u v))
    else (.blue, Assembly.toWeight (b u v)), by intro u v; dsimp only; rw [R.symm u v,rs u v,bs u v]⟩
  have toVal {x : Nat} (good : Rooted.Weight x) : (Assembly.toWeight x).val = x := by
    rcases good with rfl|rfl <;> decide
  have re u v (h : R.adj u v = true) : (L.label u v).1 = .red ∧ (L.label u v).2.val = r u v := by
    simp [L,h,toVal (rl u v h)]
  have be u v (h : B.adj u v = true) : (L.label u v).1 = .blue ∧ (L.label u v).2.val = b u v := by
    have no : ¬ R.adj u v = true := fun e => apart u v e h
    simp [L,no,toVal (bl u v h)]
  have redVal (u : Fin n) : Graph.colourSum L .red u = weightedDegree R r u := by
    unfold Graph.colourSum weightedDegree
    apply congrArg (fun f : Fin n → Nat => (List.ofFn f).sum); funext z
    cases ht : R.adj u z <;> simp [L,G,edgeUnion,ht,toVal,rl]
  have blueVal (u : Fin n) : Graph.colourSum L .blue u = weightedDegree B b u := by
    unfold Graph.colourSum weightedDegree
    apply congrArg (fun f : Fin n → Nat => (List.ofFn f).sum); funext z
    cases ht : B.adj u z with
    | true =>
      have no : ¬ R.adj u z = true := fun h => apart u z h ht
      simp [L,G,edgeUnion,ht,no,toVal (bl u z ht)]
    | false => cases hr : R.adj u z <;> simp [L,G,edgeUnion,ht,hr]
  refine ⟨L,?_,?_,re,be⟩
  · rintro u v ⟨⟨e,c⟩,q⟩
    have er : ¬ R.adj u v = true := fun h => by simp [(re u v h).1] at c
    have eb : B.adj u v = true := by simpa [G,edgeUnion,er] using e
    exact bp u v eb (by simpa [blueVal] using q)
  · rintro u v ⟨⟨e,c⟩,q⟩
    have er : R.adj u v = true := by
      cases h : R.adj u v with
      | true => rfl
      | false => simp [L,h] at c
    exact rp u v er (by simpa [redVal] using q)

/-- Both colours on the given decomposition. The supplied internal red weights
and all blue edge weights are preserved. -/
theorem standard_of_gap (H T B : Graph.Simple n) (a b : Fin n → Fin n → Nat)
    (disjoint : ∀ u v, H.adj u v = true → T.adj u v ≠ true)
    (apart : ∀ u v, (edgeUnion H T).adj u v = true → B.adj u v ≠ true)
    (sym : ∀ u v, a u v = a v u) (legal : ∀ u v, H.adj u v = true → Rooted.Weight (a u v))
    (bs : ∀ u v, b u v = b v u) (bl : ∀ u v, B.adj u v = true → Rooted.Weight (b u v))
    (bp : ∀ u v, B.adj u v = true → weightedDegree B b u ≠ weightedDegree B b v)
    (forest : ForestChoice.Forest (fun u v => T.adj u v = true))
    (side : Fin n → Bool) (flip : ∀ u v, T.adj u v = true → side v = !(side u))
    (interior : ∀ u v, H.adj u v = true → side u = true)
    (leaf : ∀ u v, H.adj u v = true → ∃ y, T.adj u y = true ∧ ∀ z,T.adj u z = true → z = y)
    (noSingle : ∀ u v, (edgeUnion H T).adj u v = true → ¬ SingleAt (edgeUnion H T) u v)
    (gap : ∀ u v, H.adj u v = true →
      weightedDegree H a u + 2 ≤ weightedDegree H a v ∨ weightedDegree H a v + 2 ≤ weightedDegree H a u) :
    ∃ L : Graph.Labelling (edgeUnion (edgeUnion H T) B), Graph.BlueProper L ∧
      (∀ u v, ¬ Graph.Conflict L .red u v) ∧
      (∀ u v, H.adj u v = true → (L.label u v).1 = .red ∧ (L.label u v).2.val = a u v) ∧
      (∀ u v, B.adj u v = true → (L.label u v).1 = .blue ∧ (L.label u v).2.val = b u v) := by
  obtain ⟨r,rs,rl,keep,iso,inside⟩ := fixedInterior H T a disjoint sym legal forest side flip interior leaf
  have proper u v (edge : (edgeUnion H T).adj u v = true) :
      weightedDegree (edgeUnion H T) r u ≠ weightedDegree (edgeUnion H T) r v := by
    cases h : H.adj u v with
    | true => exact inside u v h (gap u v h)
    | false =>
      have et : T.adj u v = true := by simpa [edgeUnion,h] using edge
      exact fun eq => noSingle u v edge (iso u v et eq)
  obtain ⟨L,blue,red,fromR,fromB⟩ := attachBlue _ B r b apart rs bs rl bl proper bp
  refine ⟨L,blue,red,?_,fromB⟩
  intro u v hu
  have eh : (edgeUnion H T).adj u v = true := by simp [edgeUnion,hu]
  simpa [keep u v hu] using fromR u v eh

end Formal22.InteriorGap
