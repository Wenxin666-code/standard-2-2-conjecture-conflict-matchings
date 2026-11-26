import Std

namespace Formal22

/-- Corresponding entries of two lists satisfy the given relation. -/
inductive Aligned {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Aligned R [] []
  | cons {x y xs ys} : R x y → Aligned R xs ys → Aligned R (x :: xs) (y :: ys)

theorem Aligned.length_eq {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Aligned R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- A state is indexed by the parent weight `b` and the number `j` of heavy child edges. -/
def Feasible (ks : List Nat) (b j : Nat) : Prop :=
  j ≤ ks.length ∧
  ks.count (b + ks.length + j - 1) ≤ j ∧
  ks.count (b + ks.length + j - 2) ≤ ks.length - j

private theorem disjoint_counts (ks : List Nat) {a b : Nat} (hab : a ≠ b) :
    ks.count a + ks.count b ≤ ks.length := by
  induction ks with
  | nil => simp
  | cons x ks ih =>
    by_cases ha : x = a <;> by_cases hb : x = b <;>
      simp [List.count_cons, ha, hb, hab, Ne.symm hab] <;> omega

private theorem buildWeights (ks : List Nat) (s : Nat) (hs : 2 ≤ s) (j : Nat)
    (hle : j ≤ ks.length) (hHeavy : ks.count (s-1) ≤ j)
    (hLight : ks.count (s-2) ≤ ks.length-j) :
    ∃ ws : List Nat,
      Aligned (fun c w => (w = 1 ∨ w = 2) ∧ c+w ≠ s) ks ws ∧
      ws.sum = ks.length+j := by
  induction ks generalizing j with
  | nil =>
    have : j = 0 := by simpa using hle
    exact ⟨[], .nil, by simp [this]⟩
  | cons x ks ih =>
    simp only [List.length_cons] at hle hLight ⊢
    have hsep : s-1 ≠ s-2 := by omega
    by_cases ha : x = s-1
    · have hb : x ≠ s-2 := by omega
      simp [List.count_cons, ha, hsep] at hHeavy hLight
      obtain ⟨ws, hw, hsum⟩ := ih (j-1) (by omega) (by omega) (by omega)
      exact ⟨2::ws, .cons ⟨Or.inr rfl, by omega⟩ hw, by simp [hsum]; omega⟩
    · by_cases hb : x = s-2
      · simp [List.count_cons, ha, hb, Ne.symm hsep] at hHeavy hLight
        obtain ⟨ws, hw, hsum⟩ := ih j (by omega) (by omega) (by omega)
        exact ⟨1::ws, .cons ⟨Or.inl rfl, by omega⟩ hw, by simp [hsum]; omega⟩
      · simp [List.count_cons, ha, hb] at hHeavy hLight
        by_cases slack : ks.count (s-1) < j
        · obtain ⟨ws, hw, hsum⟩ := ih (j-1) (by omega) (by omega) (by omega)
          exact ⟨2::ws, .cons ⟨Or.inr rfl, by omega⟩ hw, by simp [hsum]; omega⟩
        · have hc := disjoint_counts ks hsep
          obtain ⟨ws, hw, hsum⟩ := ih j (by omega) (by omega) (by omega)
          exact ⟨1::ws, .cons ⟨Or.inl rfl, by omega⟩ hw, by simp [hsum]; omega⟩

theorem choices_of_feasible {ks : List Nat} {b j : Nat} (hb : 1 ≤ b)
    (h : Feasible ks b j) :
    ∃ ws : List Nat,
      Aligned (fun c w => (w = 1 ∨ w = 2) ∧ c+w ≠ b+ks.length+j) ks ws ∧
      ws.sum = ks.length+j := by
  obtain ⟨hle,hHeavy,hLight⟩ := h
  cases ks with
  | nil =>
    have : j = 0 := by simpa using hle
    exact ⟨[], .nil, by simp [this]⟩
  | cons x ks =>
    exact buildWeights _ _ (by simp; omega) _ hle hHeavy hLight

private theorem weightCounts {s : Nat} (hs : 2 ≤ s) {ks ws : List Nat}
    (h : Aligned (fun c w => (w = 1 ∨ w = 2) ∧ c+w ≠ s) ks ws) :
    ws.count 2 ≤ ks.length ∧ ks.count (s-1) ≤ ws.count 2 ∧
    ks.count (s-2) + ws.count 2 ≤ ks.length ∧ ws.sum = ks.length + ws.count 2 := by
  induction h with
  | nil => simp
  | @cons x w ks ws hxy _ ih =>
    obtain ⟨hw,hne⟩ := hxy
    rcases hw with rfl | rfl
    · have ha : x ≠ s-1 := by omega
      by_cases hb : x = s-2 <;>
        simp [List.count_cons, ha, hb, (show s-2 ≠ s-1 by omega)] <;> omega
    · have hb : x ≠ s-2 := by omega
      by_cases ha : x = s-1 <;>
        simp [List.count_cons, ha, hb, (show s-1 ≠ s-2 by omega)] <;> omega

/-- Exact form of the two multiplicity inequalities (*) in the tree proof. -/
theorem feasible_iff_choices {ks : List Nat} {b j : Nat} (hb : 1 ≤ b) :
    Feasible ks b j ↔ ∃ ws : List Nat,
      Aligned (fun c w => (w = 1 ∨ w = 2) ∧ c+w ≠ b+ks.length+j) ks ws ∧
      ws.sum = ks.length+j := by
  refine ⟨choices_of_feasible hb, ?_⟩
  rintro ⟨ws, hp, hsum⟩
  cases ks with
  | nil =>
    cases hp
    simp at hsum
    simp [Feasible, ← hsum]
  | cons x ks =>
    have hs : 2 ≤ b + (x::ks).length + j := by simp; omega
    obtain ⟨h1,h2,h3,h4⟩ := weightCounts hs hp
    have hct : ws.count 2 = j := by omega
    exact ⟨by omega, by omega, by omega⟩

/-- The two-parent-weight alternative for one or two children. -/
theorem smallBranches (ks : List Nat) (hpos : 0 < ks.length) (hk : ks.length ≤ 2) :
    (∃ b j₁ j₂ : Nat, (b=1 ∨ b=2) ∧ j₁<j₂ ∧ j₂≤ks.length ∧
      Feasible ks b j₁ ∧ Feasible ks b j₂) ∨
    (ks = [3,3] ∧ Feasible ks 1 0 ∧ Feasible ks 2 2) := by
  cases ks with
  | nil => simp at hpos
  | cons x xs =>
    cases xs with
    | nil =>
      left
      by_cases h : x = 1
      · subst x
        exact ⟨2,0,1,Or.inr rfl,by decide,by simp,by simp [Feasible,List.count_cons],by simp [Feasible,List.count_cons]⟩
      · refine ⟨1,0,1,Or.inl rfl,by decide,by simp,?_,?_⟩
        · apply (feasible_iff_choices (by decide)).2
          exact ⟨[1], .cons ⟨Or.inl rfl, by simp; omega⟩ .nil, rfl⟩
        · apply (feasible_iff_choices (by decide)).2
          exact ⟨[2], .cons ⟨Or.inr rfl, by simp; omega⟩ .nil, rfl⟩
    | cons y ys =>
      cases ys with
      | cons z zs => simp at hk
      | nil =>
        by_cases hx2 : x = 2 <;> by_cases hx3 : x = 3 <;> by_cases hx4 : x = 4 <;>
          by_cases hy2 : y = 2 <;> by_cases hy3 : y = 3 <;> by_cases hy4 : y = 4
        all_goals first | omega | skip
        all_goals first
          | right; simp_all [Feasible, List.count_cons]; done
          | left; refine ⟨1,0,1,Or.inl rfl,by decide,by simp,?_,?_⟩ <;>
              simp_all [Feasible, List.count_cons] <;> (repeat' split) <;> omega
          | left; refine ⟨1,0,2,Or.inl rfl,by decide,by simp,?_,?_⟩ <;>
              simp_all [Feasible, List.count_cons] <;> (repeat' split) <;> omega
          | left; refine ⟨1,1,2,Or.inl rfl,by decide,by simp,?_,?_⟩ <;>
              simp_all [Feasible, List.count_cons] <;> (repeat' split) <;> omega
          | left; refine ⟨2,0,1,Or.inr rfl,by decide,by simp,?_,?_⟩ <;>
              simp_all [Feasible, List.count_cons] <;> (repeat' split) <;> omega
          | left; refine ⟨2,0,2,Or.inr rfl,by decide,by simp,?_,?_⟩ <;>
              simp_all [Feasible, List.count_cons] <;> (repeat' split) <;> omega
          | left; refine ⟨2,1,2,Or.inr rfl,by decide,by simp,?_,?_⟩ <;>
              simp_all [Feasible, List.count_cons] <;> (repeat' split) <;> omega

end Formal22
