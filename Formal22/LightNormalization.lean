import Formal22.RedMatching

namespace Formal22.Graph
variable {n : Nat} {G : Simple n}

/-- All conflicts in one finite simple graph have the same colour and weight,
and their endpoints are pairwise disjoint. -/
def LightRedMatching (L : Labelling G) : Prop :=
  BlueProper L ∧ IsMatching (Conflict L .red) ∧
    ∀ u v, Conflict L .red u v → (L.label u v).2 = .one

def LightRedMatchingStatement : Prop :=
  ∀ (n : Nat) (G : Simple n), ∃ L : Labelling G, LightRedMatching L

private def Alone (L : Labelling G) (u v : Fin n) : Prop :=
  HasColour L .red u v ∧ (∀ z, HasColour L .red u z → v=z) ∧
    (∀ z, HasColour L .red v z → u=z)

private theorem red_flip (L : Labelling G) {u v} (e : HasColour L .red u v) :
    HasColour L .red v u := by simpa [HasColour,G.symm v u,L.symm v u] using e

private theorem alone_sym (L : Labelling G) (u v) : Alone L u v ↔ Alone L v u :=
  ⟨fun a => ⟨red_flip L a.1,a.2.2,a.2.1⟩,fun a => ⟨red_flip L a.1,a.2.2,a.2.1⟩⟩

/-- A red component consisting of one edge may be assigned weight one.
The other red components and every blue edge retain all of their sums. -/
theorem normalize_isolated (L : Labelling G) (bp : BlueProper L)
    (matching : IsMatching (Conflict L .red))
    (cover : ∀ x y,Conflict L .red x y → (L.label x y).2 = .one ∨
      ((∀ z,HasColour L .red x z → y=z) ∧ (∀ z,HasColour L .red y z → x=z))) :
    ∃ M : Labelling G, LightRedMatching M := by
  classical
  let M : Labelling G := ⟨fun u v => if Alone L u v then (.red, .one) else L.label u v,
    fun u v => by simp [alone_sym L u v,L.symm u v]⟩
  have colour (u v) : (M.label u v).1 = (L.label u v).1 := by
    by_cases a : Alone L u v
    · simp [M,a,a.1.2]
    · simp [M,a]
  have original {u v} (e : Conflict M .red u v) : HasColour L .red u v :=
    ⟨e.1.1,(colour u v).symm.trans e.1.2⟩
  have blue (u) : colourSum M .blue u = colourSum L .blue u := by
    unfold colourSum
    apply congrArg (fun f : Fin n → Nat => (List.ofFn f).sum)
    funext v
    by_cases a : Alone L u v
    · simp [M,a,a.1.2]
    · simp [M,a]
  have old {u v} (e : Conflict M .red u v) (no : ¬Alone L u v) : Conflict L .red u v := by
    have keep {x y} (xy : HasColour L .red x y) (nxy : ¬Alone L x y) :
        colourSum M .red x = colourSum L .red x := by
      unfold colourSum
      apply congrArg (fun f : Fin n → Nat => (List.ofFn f).sum)
      funext z
      have away : ¬ Alone L x z := by
        intro a
        obtain rfl : z=y := a.2.1 y xy
        exact nxy a
      simp [M,away]
    have red := original e
    have he := e.2
    rw [keep red no,keep (red_flip L red) (fun a => no ((alone_sym L v u).mp a))] at he
    exact ⟨red,he⟩
  refine ⟨M,?_,?_,?_⟩
  · intro u v bad
    exact bp u v ⟨⟨bad.1.1,(colour u v).symm.trans bad.1.2⟩,by simpa only [blue] using bad.2⟩
  · intro x y z e f
    by_cases a : Alone L x y
    · exact a.2.1 z (original f)
    by_cases b : Alone L x z
    · exact (b.2.1 y (original e)).symm
    exact matching x y z (old e a) (old f b)
  · intro x y e
    by_cases a : Alone L x y
    · simp [M,a]
    rcases cover x y (old e a) with light | isolated
    · simpa [M,a] using light
    · exact (a ⟨original e,isolated⟩).elim

end Formal22.Graph
