import Std

/-! Finite simple graphs are enumerated by `Fin n`. Labels are symmetric and only
adjacent pairs contribute to vertex sums. Statements below concern the standard
(same-colour) convention of Baudon–Bensmail–Vayssieres. -/

namespace Formal22

namespace Graph

structure Simple (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

inductive Colour where
  | red | blue
  deriving DecidableEq

inductive Weight where
  | one | two
  deriving DecidableEq

def Weight.val : Weight → Nat
  | .one => 1
  | .two => 2

structure Labelling {n : Nat} (G : Simple n) where
  label : Fin n → Fin n → Colour × Weight
  symm : ∀ u v, label u v = label v u

variable {n : Nat} {G : Simple n}

def HasColour (L : Labelling G) (c : Colour) (u v : Fin n) : Prop :=
  G.adj u v = true ∧ (L.label u v).1 = c

def colourSum (L : Labelling G) (c : Colour) (v : Fin n) : Nat :=
  (List.ofFn (n := n) fun u =>
    if G.adj v u && decide ((L.label v u).1 = c) then (L.label v u).2.val else 0).sum

def Conflict (L : Labelling G) (c : Colour) (u v : Fin n) : Prop :=
  HasColour L c u v ∧ colourSum L c u = colourSum L c v

def IsMatching {V : Type} (R : V → V → Prop) : Prop :=
  ∀ v u z, R v u → R v z → u = z

def BlueProper (L : Labelling G) : Prop :=
  ∀ u v, ¬ Conflict L .blue u v

/-- The precise unrestricted target of paper Theorem 1.1. This definition
records the claim; statements proved below are explicitly named separately. -/
def RedMatchingStatement : Prop :=
  ∀ (n : Nat) (G : Simple n), ∃ L : Labelling G,
    BlueProper L ∧ IsMatching (Conflict L .red)

/-- The oriented relation between a client and its chosen host, symmetrized. -/
def Spoke {V : Type} (client : V → Prop) (host : V → V) (u v : V) : Prop :=
  (client u ∧ host u = v) ∨ (client v ∧ host v = u)

/-- If each host receives distinct client scores, equal-score spokes are a matching. -/
theorem equalSpokes_match {V : Type} (client : V → Prop) (host : V → V) (score : V → Nat)
    (outside : ∀ u, client u → ¬ client (host u))
    (distinct : ∀ u z, client u → client z → host u = host z → score u = score z → u = z) :
    IsMatching (fun v u => Spoke client host v u ∧ score v = score u) := by
  intro v u z hu hz
  rcases hu with ⟨hu, eu⟩
  rcases hz with ⟨hz, ez⟩
  rcases hu with ⟨cv, vu⟩ | ⟨cu, uv⟩
  · rcases hz with ⟨_, vz⟩ | ⟨cz, zv⟩
    · exact vu.symm.trans vz
    · exact False.elim (outside z cz (zv ▸ cv))
  · rcases hz with ⟨cv, _⟩ | ⟨cz, zv⟩
    · exact False.elim (outside u cu (uv ▸ cv))
    · exact distinct u z cu cz (uv.trans zv.symm) (eu.symm.trans ez)

/-- If the only other conflicts are isolated red edges, adding them preserves
the matching. The conclusion uses the actual sums of the original graph. -/
theorem matching_from_spokes (L : Labelling G) (client : Fin n → Prop) (host : Fin n → Fin n)
    (outside : ∀ u, client u → ¬ client (host u))
    (distinct : ∀ u z, client u → client z → host u = host z →
      colourSum L .red u = colourSum L .red z → u = z)
    (cover : ∀ v u, Conflict L .red v u →
      (∀ z, HasColour L .red v z → u = z) ∨ Spoke client host v u) :
    IsMatching (Conflict L .red) := by
  intro v u z hu hz
  rcases cover v u hu with iso | su
  · exact iso z hz.1
  rcases cover v z hz with iso | sz
  · exact (iso u hu.1).symm
  exact equalSpokes_match client host (colourSum L .red) outside distinct v u z
    ⟨su, hu.2⟩ ⟨sz, hz.2⟩

/-- The scalar step of Proposition 2.3: adding one incident edge of weight 1 or 2
at each endpoint cannot close a gap of two or more. -/
theorem gap_survives (u v : Nat) (a b : Weight) (gap : u + 2 ≤ v ∨ v + 2 ≤ u) :
    u + a.val ≠ v + b.val := by
  cases a <;> cases b <;> simp [Weight.val] <;> omega

end Graph
end Formal22
