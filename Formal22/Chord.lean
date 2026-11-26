import Formal22.Parity

/-! The parity and numerical parts of the one-chord repair.
The initial matrix fixes the edge weights at exceptional vertices. -/
namespace Formal22.Parity

variable {n : Nat}

def degree (G : Graph.Simple n) (x : Fin n) : Nat :=
  (List.ofFn (n := n) fun y => if G.adj x y then 1 else 0).sum

private theorem bounded_sum {m : Nat} (f g : Fin m → Nat) (h : ∀ i, f i ≤ 2 * g i) :
    (List.ofFn f).sum ≤ 2 * (List.ofFn g).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    have t := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    have z := h 0
    simp only [List.ofFn_succ, List.sum_cons]
    omega

theorem degree_bound (G : Graph.Simple n) (w : Bits n) (x : Fin n) :
    weightedDegree G w x ≤ 2 * degree G x := by
  apply bounded_sum
  intro i
  cases G.adj x i <;> cases w x i <;> decide

def Frozen (free : Fin n → Fin n → Prop) (x : Fin n) := ∀ y, ¬ free x y

def flipped (side : Fin n → Bool) (h v : Fin n) := if v = h then !side v else side v

/-- After adding a chord from h to its own shore, all ordinary edges
away from h still cross the old cut. Give h an initial sum greater than four;
an opposite-shore neighbour either has degree at most two or has a fixed,
different sum. Vertices whose targets are unmet must be mutually reachable
using adjustable edges. -/
theorem repair_one_chord (G : Graph.Simple n) (side : Fin n → Bool) (h : Fin n)
    (free : Fin n → Fin n → Prop) (rs : ∀ x y, free x y → free y x)
    (within : ∀ x y, free x y → G.adj x y = true)
    (w : Bits n) (sym : Symmetric w) (zeroOff : ∀ x y, G.adj x y = false → w x y = false)
    (odd : sumBits side = true)
    (cross : ∀ x y, G.adj x y = true → x ≠ h → y ≠ h → side x ≠ side y)
    (connected : ∀ x ∈ disagreements w (flipped side h),
      ∀ y ∈ disagreements w (flipped side h), Walk free x y)
    (frozenH : Frozen free h) (largeH : 4 < weightedDegree G w h)
    (guards : ∀ y, G.adj h y = true → side h ≠ side y →
      degree G y ≤ 2 ∨ (Frozen free y ∧ weightedDegree G w h ≠ weightedDegree G w y)) :
    ∃ t : Bits n, Symmetric t ∧ (∀ x y, ¬free x y → t x y = w x y) ∧
      ∀ x y, G.adj x y = true → weightedDegree G t x ≠ weightedDegree G t y := by
  have diag (v : Fin n) := zeroOff v v (G.loopless v)
  have even := disagreements_even w sym diag _ (flip_target_even side h odd)
  obtain ⟨t, hs, hk, hp⟩ := realise_weighted_targets G free rs within w sym zeroOff
    (flipped side h) connected even
  have pinned (v : Fin n) (f : Frozen free v) : weightedDegree G t v = weightedDegree G w v := by
    have row : t v = w v := funext fun u => hk v u (f u)
    simp [weightedDegree, row]
  have byParity (x y : Fin n) (sep : flipped side h x ≠ flipped side h y) :
      weightedDegree G t x ≠ weightedDegree G t y := by
    intro eq
    exact sep ((hp x).symm.trans ((congrArg (fun k : Nat => decide (k%2=1)) eq).trans (hp y)))
  have atH (y : Fin n) (edge : G.adj h y = true) :
      weightedDegree G t h ≠ weightedDegree G t y := by
    have ne : y ≠ h := by
      intro e
      subst y
      simp [G.loopless] at edge
    by_cases together : side h = side y
    · apply byParity
      simp [flipped, ne, together]
    · rcases guards y edge together with low | ⟨f, e⟩
      · have bound := degree_bound G t y
        rw [pinned h frozenH]
        omega
      · simpa only [pinned h frozenH, pinned y f] using e
  refine ⟨t, hs, hk, fun x y edge => ?_⟩
  by_cases xh : x = h
  · exact xh ▸ atH y (xh ▸ edge)
  by_cases yh : y = h
  · subst y
    exact Ne.symm (atH x (by simpa only [G.symm h x] using edge))
  · apply byParity
    simpa only [flipped, xh, yh, ↓reduceIte] using cross x y edge xh yh

/-- If the second old neighbour has at least two other edges, their initial
sum f can always be chosen to distinguish it from the chord endpoint h.
The two allowed values of f are achieved by doubling zero or two edges. -/
theorem chord_initial_weights (d : Nat) (hd : 2 ≤ d) :
    ∃ c f : Nat, (c = 1 ∨ c = 2) ∧ (f = d ∨ f = d + 2) ∧ f ≤ 2*d ∧
      (2+f)%2 = (4+c)%2 ∧ 2+f ≠ 4+c := by
  by_cases odd : d%2 = 1
  · by_cases eq : d = 3
    · exact ⟨1,d+2,Or.inl rfl,Or.inr rfl,by omega,by omega,by omega⟩
    · exact ⟨1,d,Or.inl rfl,Or.inl rfl,by omega,by omega,by omega⟩
  · by_cases eq : d = 4
    · exact ⟨2,d+2,Or.inr rfl,Or.inr rfl,by omega,by omega,by omega⟩
    · exact ⟨2,d,Or.inr rfl,Or.inl rfl,by omega,by omega,by omega⟩

end Formal22.Parity
