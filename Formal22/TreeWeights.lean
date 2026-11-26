import Formal22.Tree
import Formal22.TreeTransfer

/-! Read admissible weights back from a rooted tree certificate on the original
vertices of a finite simple graph. -/
namespace Formal22.TreeGraph

open Formal22
variable {n : Nat} {G : Graph.Simple n}

namespace Rooting

private abbrev State (R : Rooting G) (p : Fin n → Nat) (side : Fin n → Bool) (v : Fin n) :=
  { q : Nat × Nat // Rooted.Fits (side v) (R.encode p v) q.1 q.2 }

private structure ChildData (R : Rooting G) (p : Fin n → Nat) (side : Fin n → Bool)
    (v : Fin n) (q : State R p side v) where
  weight : Fin (R.kids v).length → Nat
  score : Fin (R.kids v).length → Nat
  legal : ∀ i, Rooted.Weight (weight i)
  fit : ∀ i, Rooted.Fits (!(side v)) (R.encode p ((R.kids v).get i)) (weight i) (score i)
  diff : ∀ i, score i ≠ q.val.2
  sum : q.val.2 = (if side v then p v else 0) + Rooted.total weight + q.val.1

private noncomputable def expand (R : Rooting G) (p : Fin n → Nat) (side : Fin n → Bool)
    (v : Fin n) (q : State R p side v) : ChildData R p side v q := by
  obtain ⟨⟨a,s⟩,h⟩ := q
  rw [R.encode_eq p v] at h
  have data := Rooted.fits_iff.mp h
  exact Classical.choice (by
    obtain ⟨w,z,hw,hz,he,hs⟩ := data
    exact ⟨⟨w,z,hw,hz,he,hs⟩⟩)

private noncomputable def descend (R : Rooting G) (p : Fin n → Nat) (side : Fin n → Bool)
    (flip : ∀ u v, G.adj u v = true → side v = !(side u))
    (u v : Fin n) (q : State R p side u) (i : Fin (R.kids u).length)
    (hi : (R.kids u).get i = v) : State R p side v := by
  let d := expand R p side u q
  refine ⟨(d.weight i,d.score i), ?_⟩
  have he := (R.adj_iff u ((R.kids u).get i)).mpr (Or.inr (R.child_spec u i))
  have hs := flip u _ he
  subst v
  rw [hs]
  exact d.fit i

private noncomputable def follow {D : Fin n → Type} (R : Rooting G) (start : D R.root)
    (next : ∀ u v, D u → ∀ i : Fin (R.kids u).length, (R.kids u).get i = v → D v)
    (v : Fin n) : D v :=
  if eq : v = R.root then eq.symm ▸ start
  else
    let idx := R.indexInParent v eq
    next (R.parent v) v (follow R start next (R.parent v)) idx (R.get_indexInParent v eq)
termination_by R.depth v
decreasing_by have h := R.step v eq; omega

private theorem follow_root {D : Fin n → Type} (R : Rooting G) (start : D R.root)
    (next : ∀ u v, D u → ∀ i : Fin (R.kids u).length, (R.kids u).get i = v → D v) :
    follow R start next R.root = start := by rw [follow]; simp

private theorem follow_child {D : Fin n → Type} (R : Rooting G) (start : D R.root)
    (next : ∀ u v, D u → ∀ i : Fin (R.kids u).length, (R.kids u).get i = v → D v)
    (u v : Fin n) (i : Fin (R.kids u).length) (hv : (R.kids u).get i = v) :
    follow R start next v = next u v (follow R start next u) i hv := by
  have spec := R.child_spec u i
  rw [hv] at spec
  obtain ⟨ne,hp⟩ := spec
  subst u
  rw [follow, dif_neg ne]
  have ii := R.kid_index_unique (R.parent v) ((R.get_indexInParent v ne).trans hv.symm)
  cases ii
  rfl

/-- Incidence sum on the original graph. Only actual edges contribute. -/
def weightedDegree (G : Graph.Simple n) (w : Fin n → Fin n → Nat) (v : Fin n) : Nat :=
  (List.ofFn (fun u => if G.adj v u then w v u else 0)).sum

/-- A single symmetric weight assignment distinguishes every adjacent pair after
adding the prescribed vertex offsets. Values away from edges are immaterial. -/
def ProperOffset (G : Graph.Simple n) (p : Fin n → Nat) : Prop :=
  ∃ w : Fin n → Fin n → Nat, (∀ u v, w u v = w v u) ∧
    (∀ u v, G.adj u v = true → Rooted.Weight (w u v)) ∧
    ∀ u v, G.adj u v = true →
      p u + weightedDegree G w u ≠ p v + weightedDegree G w v

private theorem decode (R : Rooting G) (p : Fin n → Nat) (side : Fin n → Bool)
    (flip : ∀ u v, G.adj u v = true → side v = !(side u))
    (off : ∀ v, side v = false → p v = 0)
    (s : Nat) (h : Rooted.Fits (side R.root) (R.encode p R.root) 0 s) :
    ProperOffset G p := by
  let start : State R p side R.root := ⟨(0,s),h⟩
  let next := descend R p side flip
  let st := follow R start next
  let inc := fun v => (st v).val.1
  let score := fun v => (st v).val.2
  let data := fun v => expand R p side v (st v)
  have child (u : Fin n) (i : Fin (R.kids u).length) :
      (st ((R.kids u).get i)).val = ((data u).weight i,(data u).score i) := by
    have hh := follow_child R start next u _ i rfl
    exact congrArg Subtype.val hh
  have inWeight (u : Fin n) (i : Fin (R.kids u).length) :
      inc ((R.kids u).get i) = (data u).weight i := congrArg Prod.fst (child u i)
  have scWeight (u : Fin n) (i : Fin (R.kids u).length) :
      score ((R.kids u).get i) = (data u).score i := congrArg Prod.snd (child u i)
  have top : inc R.root = 0 := congrArg (fun x => x.val.1) (follow_root R start next)
  let w := R.edgeWeight inc
  have sumGraph (u : Fin n) : score u = p u + weightedDegree G w u := by
    have hs := (data u).sum
    change score u = (if side u then p u else 0) + Rooted.total (data u).weight + inc u at hs
    unfold weightedDegree
    rw [R.neighborSum_eq]
    have offset : (if side u then p u else 0) = p u := by
      cases eq : side u with
      | false => simp [off u eq]
      | true => simp
    rw [offset] at hs
    have equalWeights : (fun i : Fin (R.kids u).length => inc ((R.kids u).get i)) =
        (data u).weight := funext (inWeight u)
    rw [equalWeights]
    unfold Rooted.total at hs
    by_cases hr : u = R.root
    · have hi : inc u = 0 := hr ▸ top
      simp [hr,top] at *
      omega
    · simp [hr]
      omega
  have goodChild (u v : Fin n) (ne : v ≠ R.root) (hp : R.parent v = u) :
      Rooted.Weight (w u v) ∧ score u ≠ score v := by
    obtain ⟨i,hi⟩ := List.get_of_mem ((R.mem_kids v u).mpr ⟨ne,hp⟩)
    subst v
    have hw := R.edgeWeight_child inc u i
    have hz := (data u).diff i
    refine ⟨?_, ?_⟩
    · change Rooted.Weight (R.edgeWeight inc u ((R.kids u).get i))
      rw [hw,inWeight]
      exact (data u).legal i
    · rw [scWeight]
      exact Ne.symm hz
  refine ⟨w,R.edgeWeight_symm inc,?_,?_⟩
  · intro u v he
    rcases (R.adj_iff u v).mp he with ⟨hn,hp⟩ | ⟨hn,hp⟩
    · rw [show w u v = w v u from R.edgeWeight_symm inc u v]
      exact (goodChild v u hn hp).1
    · exact (goodChild u v hn hp).1
  · intro u v he
    rw [← sumGraph u, ← sumGraph v]
    rcases (R.adj_iff u v).mp he with ⟨hn,hp⟩ | ⟨hn,hp⟩
    · exact Ne.symm (goodChild v u hn hp).2
    · exact (goodChild u v hn hp).2

end Rooting

/-- Lemma 2.1 for finite simple trees. The witness is an undirected edge
weighting on the given adjacency matrix, with the original offsets at vertices. -/
theorem oneShoreTree (tree : IsTree G) (hn : 3 ≤ n)
    (side : Fin n → Bool) (p : Fin n → Nat)
    (flip : ∀ u v, G.adj u v = true → side v = !(side u))
    (off : ∀ v, side v = false → p v = 0) : Rooting.ProperOffset G p := by
  let u₀ : Fin n := ⟨0,by omega⟩
  let u₁ : Fin n := ⟨1,by omega⟩
  have someRoot : ∃ v, side v = true := by
    let arbitrary := rootingOfUnique (tree.2 u₀)
    have ne : u₁ ≠ arbitrary.root := by
      change (⟨1,_⟩ : Fin n) ≠ ⟨0,_⟩
      intro h
      exact Nat.noConfusion (congrArg Fin.val h)
    have edge := (arbitrary.adj_iff (arbitrary.parent u₁) u₁).mpr (Or.inr ⟨ne,rfl⟩)
    have opposed := flip _ _ edge
    cases eq : side u₁ with
    | true => exact ⟨_,eq⟩
    | false =>
      refine ⟨arbitrary.parent u₁, ?_⟩
      cases es : side (arbitrary.parent u₁) <;> simp_all
  obtain ⟨r,hr⟩ := someRoot
  let R := rootingOfUnique (tree.2 r)
  obtain ⟨s,valid⟩ := Rooted.properTree (R.encode p R.root) (R.encode_not_singleEdge p hn)
  have rs : side R.root = true := hr
  exact R.decode p side flip off s (rs.symm ▸ valid)

/-- On a two-vertex tree the only edge adds the same amount at both ends.
For a one-shore offset, this is exactly positivity of the offset at its X end. -/
theorem singleEdge_iff (H : Graph.Simple 2) (edge : H.adj 0 1 = true) (p : Fin 2 → Nat) :
    Rooting.ProperOffset H p ↔ p 0 ≠ p 1 := by
  have rev : H.adj 1 0 = true := (H.symm 1 0).trans edge
  have left (w : Fin 2 → Fin 2 → Nat) :
      Rooting.weightedDegree H w 0 = w 0 1 := by
    change (if H.adj 0 0 then w 0 0 else 0) + (if H.adj 0 1 then w 0 1 else 0) = _
    simp [H.loopless,edge]
  have right (w : Fin 2 → Fin 2 → Nat) :
      Rooting.weightedDegree H w 1 = w 1 0 := by
    change (if H.adj 1 0 then w 1 0 else 0) + (if H.adj 1 1 then w 1 1 else 0) = _
    simp [H.loopless,rev]
  constructor
  · rintro ⟨w, symm, _, good⟩ eq
    have contra := good 0 1 edge
    rw [left,right,symm 0 1,eq] at contra
    exact contra rfl
  · intro ne
    let w : Fin 2 → Fin 2 → Nat := fun _ _ => 1
    refine ⟨w, fun _ _ => rfl, fun _ _ _ => Or.inl rfl, ?_⟩
    intro u v e
    have cases₂ (a : Fin 2) : a = 0 ∨ a = 1 := by
      have h := a.isLt
      rcases (show a.val = 0 ∨ a.val = 1 by omega) with h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases cases₂ u with rfl|rfl <;> rcases cases₂ v with rfl|rfl
    · simp [H.loopless] at e
    · rw [left,right]
      exact fun eq => ne (Nat.add_right_cancel eq)
    · rw [right,left]
      exact fun eq => ne.symm (Nat.add_right_cancel eq)
    · simp [H.loopless] at e

end Formal22.TreeGraph
