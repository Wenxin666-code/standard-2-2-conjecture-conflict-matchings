import Formal22.LightNormalization

/-! A simple path in the union of both conflict colours has at most one edge
under a light red conflict matching. -/
namespace Formal22.ConflictPaths
open Graph

variable {n : Nat} {G : Simple n} {L : Labelling G}

def ConflictEdge (L : Labelling G) (x y : Fin n) :=
  Conflict L .red x y ∨ Conflict L .blue x y

private theorem conflictReverse {c : Colour} {u v : Fin n} (e : Conflict L c u v) :
    Conflict L c v u :=
  ⟨⟨(G.symm _ _).trans e.1.1,by rw [L.symm]; exact e.1.2⟩,e.2.symm⟩

theorem red_and_light (h : LightRedMatching L) {x y} (e : ConflictEdge L x y) :
    Conflict L .red x y ∧ L.label x y = (.red,.one) := by
  have red := e.resolve_right (h.1 x y)
  exact ⟨red,Prod.ext red.1.2 (h.2.2 x y red)⟩

/-- The parameter k counts edges; all k+1 vertices are distinct. -/
structure SimplePath (L : Labelling G) (k : Nat) where
  vertex : Fin (k+1) → Fin n
  injective : ∀ i j, vertex i=vertex j → i=j
  edge : ∀ i : Fin k, ConflictEdge L (vertex i.castSucc) (vertex i.succ)

def Alternates {k : Nat} (p : SimplePath L k) : Prop :=
  ∀ i j : Fin k, j.val = i.val+1 →
    (L.label (p.vertex i.castSucc) (p.vertex i.succ)).1 ≠
    (L.label (p.vertex j.castSucc) (p.vertex j.succ)).1

theorem length_le_one (h : LightRedMatching L) {k : Nat} (p : SimplePath L k) : k ≤ 1 := by
  apply Classical.byContradiction
  intro large
  have e₀ := (red_and_light h (p.edge ⟨0,by omega⟩)).1
  have e₁ := (red_and_light h (p.edge ⟨1,by omega⟩)).1
  have repeated := h.2.1 _ _ _ (conflictReverse e₀) e₁
  have impossible := congrArg Fin.val (p.injective _ _ repeated)
  change 0 = 2 at impossible
  contradiction

theorem alternates (h : LightRedMatching L) {k : Nat} (p : SimplePath L k) : Alternates p := by
  have bound := length_le_one h p
  intro i j succ
  have := j.isLt
  omega

/-- A cycle has distinct vertices and closes from the last vertex back to the
first. Simple undirected cycles have length at least three. -/
structure SimpleCycle (L : Labelling G) (k : Nat) where
  length_ge_three : 3 ≤ k
  vertex : Fin k → Fin n
  injective : ∀ i j, vertex i=vertex j → i=j
  edge : ∀ i : Fin k, ConflictEdge L (vertex i)
    (vertex ⟨(i.val+1)%k,Nat.mod_lt _ (by have := i.isLt; omega)⟩)

theorem no_cycle (h : LightRedMatching L) {k : Nat} (p : SimpleCycle L k) : False := by
  have big := p.length_ge_three
  have e₀ := (red_and_light h (p.edge ⟨0,by omega⟩)).1
  have e₁ := (red_and_light h (p.edge ⟨1,by omega⟩)).1
  have m₁ : 1%k=1 := Nat.mod_eq_of_lt (by omega)
  have m₂ : 2%k=2 := Nat.mod_eq_of_lt (by omega)
  change Conflict L .red (p.vertex ⟨0,_⟩) (p.vertex ⟨1%k,_⟩) at e₀
  change Conflict L .red (p.vertex ⟨1,_⟩) (p.vertex ⟨2%k,_⟩) at e₁
  have eq₁ : (⟨1%k,Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨1,by omega⟩ := Fin.ext m₁
  rw [eq₁] at e₀
  have repeated := h.2.1 _ _ _ (conflictReverse e₀) e₁
  have impossible := congrArg Fin.val (p.injective _ _ repeated)
  change 0 = 2%k at impossible
  omega

/-- The old square-root estimate follows for every natural parameter α, in
particular when α is the independence number of the graph. -/
theorem square_bound (h : LightRedMatching L) {k : Nat} (p : SimplePath L k) (α : Nat) :
    k^2 ≤ 8*(n-α)+1 := by
  have bound := length_le_one h p
  have cases : k=0 ∨ k=1 := by omega
  rcases cases with rfl|rfl <;> simp

/-- The quantitative path theorem, with its stronger unit bound and precise
edge labels, for every graph satisfying the global light-matching statement. -/
theorem paths_of_light (global : LightRedMatchingStatement) (n : Nat) (G : Simple n) :
    ∃ L : Labelling G, (∀ x y, ConflictEdge L x y → L.label x y = (.red,.one)) ∧
      (∀ k (p : SimplePath L k), k ≤ 1 ∧ Alternates p ∧ ∀ α, k^2 ≤ 8*(n-α)+1) ∧
      ∀ k, ¬Nonempty (SimpleCycle L k) := by
  obtain ⟨L,h⟩ := global n G
  exact ⟨L,fun _ _ e => (red_and_light h e).2,
    fun _ p => ⟨length_le_one h p,alternates h p,square_bound h p⟩,
    fun _ ⟨p⟩ => no_cycle h p⟩

end Formal22.ConflictPaths
