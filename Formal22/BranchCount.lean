import Formal22.BranchState

/-! Counting admissible states at a vertex with at least three children.
For a prefix of length `N`, `pref f N` sums over the indices strictly below `N`.
A shift moves a rejected state onto the index of the multiplicity responsible for it. -/

namespace Formal22

namespace BranchCounting

private def pref (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pref f n + f n

private noncomputable def mark (P : Prop) : Nat := by
  classical
  exact if P then 1 else 0

private theorem pref_mono {f g : Nat → Nat} (N : Nat) (h : ∀ i, i < N → f i ≤ g i) :
    pref f N ≤ pref g N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    simp only [pref]
    omega

private theorem pref_add (f g : Nat → Nat) (N : Nat) :
    pref (fun i => f i + g i) N = pref f N + pref g N := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [pref, ih]; omega

private theorem pref_one (N : Nat) : pref (fun _ => 1) N = N := by
  induction N with
  | zero => rfl
  | succ n ih => simp [pref, ih]

private theorem pref_zero (N : Nat) : pref (fun _ => 0) N = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [pref, ih]

private theorem pref_twice (f : Nat → Nat) (N : Nat) :
    pref (fun i => 2 * f i) N = 2 * pref f N := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [pref, ih]; omega

private theorem pref_extend (f : Nat → Nat) {i j : Nat} (h : i ≤ j) : pref f i ≤ pref f j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ n ih =>
    by_cases hi : i ≤ n
    · have hi' := ih hi
      simp only [pref]
      omega
    · have : i = n + 1 := by omega
      subst i
      exact Nat.le_refl _

private def shift (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f n

private theorem pref_shift (f : Nat → Nat) (n : Nat) : pref (shift f) (n+1) = pref f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pref (shift f) (n+1) + f n = pref f n + f n
    rw [ih]

private theorem mark_single (x d N : Nat) :
    pref (fun i => mark (x = d+i)) N = mark (d ≤ x ∧ x < d+N) := by
  classical
  induction N with
  | zero =>
    change 0 = mark (d ≤ x ∧ x < d+0)
    unfold mark
    split <;> omega
  | succ n ih =>
    rw [pref, ih]
    unfold mark
    split <;> split <;> split <;> omega

private theorem count_budget (ks : List Nat) (d N : Nat) :
    pref (fun i => ks.count (d+i)) N ≤ ks.length := by
  classical
  induction ks with
  | nil => simp [pref_zero]
  | cons x xs ih =>
    have eqf : (fun i => (x::xs).count (d+i)) =
        (fun i => xs.count (d+i) + mark (x = d+i)) := by
      funext i
      by_cases e : x = d+i
      · simp [List.count_cons, mark, e]
      · simp [List.count_cons, mark, e, Ne.symm e]
    rw [eqf, pref_add, mark_single]
    simp only [List.length_cons]
    unfold mark
    split <;> omega

/-- Each nonempty multiplicity loses strictly fewer than twice its size. -/
private def Below (u v : Nat) : Prop := (u = 0 ∧ v = 0) ∨ u < v

private theorem pref_below {f g : Nat → Nat} (h : ∀ i, Below (f i) (g i)) (N : Nat) :
    Below (pref f N) (pref g N) := by
  induction N with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ n ih =>
    have hn := h n
    unfold Below at *
    simp only [pref]
    omega

private noncomputable def high₁ (k : Nat) (c : Nat → Nat) (j : Nat) :=
  mark (j ≤ k ∧ j < c (j+1))
private noncomputable def low₁ (k : Nat) (c : Nat → Nat) (j : Nat) :=
  mark (j ≤ k ∧ k-j < c j)
private noncomputable def high₂ (k : Nat) (c : Nat → Nat) (j : Nat) :=
  mark (j ≤ k ∧ j < c (j+2))
private noncomputable def low₂ (k : Nat) (c : Nat → Nat) (j : Nat) :=
  mark (j ≤ k ∧ k-j < c (j+1))

private noncomputable def charge (k : Nat) (c : Nat → Nat) (i : Nat) :=
  shift (high₁ k c) i + low₁ k c i + shift (shift (high₂ k c)) i + shift (low₂ k c) i

private theorem charge_below (k : Nat) (hk : 3 ≤ k) (c : Nat → Nat) (i : Nat) :
    Below (charge k c i) (2*c i) := by
  classical
  cases i with
  | zero =>
    simp [Below, charge, high₁, low₁, high₂, low₂, shift, mark]
    split <;> omega
  | succ i =>
    cases i with
    | zero =>
      simp only [Below, charge, high₁, low₁, high₂, low₂, shift, mark]
      (repeat' split) <;> omega
    | succ i =>
      simp only [Below, charge, high₁, low₁, high₂, low₂, shift, mark,
        Nat.succ_eq_add_one, Nat.add_assoc]
      have hh : i+(1+1) = i+2 := by omega
      simp only [hh]
      (repeat' split) <;> omega

private theorem lower_charge (k : Nat) (c : Nat → Nat) :
    pref (high₁ k c) (k+1) + pref (low₁ k c) (k+1) +
      pref (high₂ k c) (k+1) + pref (low₂ k c) (k+1) ≤ pref (charge k c) (k+3) := by
  unfold charge
  rw [pref_add, pref_add, pref_add]
  simp only [pref_shift]
  have a := pref_extend (high₁ k c) (i := k+1) (j := k+2) (by omega)
  have b := pref_extend (low₁ k c) (i := k+1) (j := k+3) (by omega)
  have d := pref_extend (low₂ k c) (i := k+1) (j := k+2) (by omega)
  omega

private theorem two_indices (P : Nat → Prop) (N : Nat) :
    (pref (fun i => mark (P i)) N = 0) ∨
    (pref (fun i => mark (P i)) N = 1 ∧ ∃ i < N, P i) ∨
    (∃ i j, i < j ∧ j < N ∧ P i ∧ P j) := by
  classical
  induction N with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih with h | ⟨h,i,hi,hp⟩ | ⟨i,j,hij,hj,hip,hjp⟩
    · by_cases hn : P n
      · exact Or.inr (Or.inl ⟨by rw [pref, h]; simp [mark, hn], n, by omega, hn⟩)
      · exact Or.inl (by rw [pref, h]; simp [mark, hn])
    · by_cases hn : P n
      · exact Or.inr (Or.inr ⟨i,n,hi,by omega,hp,hn⟩)
      · exact Or.inr (Or.inl ⟨by rw [pref, h]; simp [mark, hn],i,by omega,hp⟩)
    · exact Or.inr (Or.inr ⟨i,j,hij,by omega,hip,hjp⟩)

theorem manyFeasible (ks : List Nat) (hk : 3 ≤ ks.length) :
    ∃ b j₁ j₂ : Nat, (b = 1 ∨ b = 2) ∧ j₁ < j₂ ∧ j₂ ≤ ks.length ∧
      Feasible ks b j₁ ∧ Feasible ks b j₂ := by
  classical
  let k := ks.length
  let c := fun i => ks.count (k-1+i)
  let g := fun b j => mark (Feasible ks b j)
  have hk' : 3 ≤ k := hk
  have hb := count_budget ks (k-1) (k+3)
  change pref c (k+3) ≤ k at hb
  have hh := pref_below (charge_below k hk' c) (k+3)
  rw [pref_twice] at hh
  have tot := lower_charge k c
  have hr₁ : ∀ j, j < k+1 → 1 ≤ g 1 j + high₁ k c j + low₁ k c j := by
    intro j hj
    have a : 1+k+j-1 = k-1+(j+1) := by omega
    have b : 1+k+j-2 = k-1+j := by omega
    change 1 ≤ mark (j ≤ k ∧ _ ∧ _) + _ + _
    unfold high₁ low₁
    change 1 ≤ mark (j ≤ k ∧ ks.count (1+k+j-1) ≤ j ∧ ks.count (1+k+j-2) ≤ k-j) +
      mark (j ≤ k ∧ j < ks.count (k-1+(j+1))) + mark (j ≤ k ∧ k-j < ks.count (k-1+j))
    rw [a,b]
    unfold mark
    (repeat' split) <;> omega
  have hr₂ : ∀ j, j < k+1 → 1 ≤ g 2 j + high₂ k c j + low₂ k c j := by
    intro j hj
    have a : 2+k+j-1 = k-1+(j+2) := by omega
    have b : 2+k+j-2 = k-1+(j+1) := by omega
    change 1 ≤ mark (j ≤ k ∧ ks.count (2+k+j-1) ≤ j ∧ ks.count (2+k+j-2) ≤ k-j) +
      mark (j ≤ k ∧ j < ks.count (k-1+(j+2))) + mark (j ≤ k ∧ k-j < ks.count (k-1+(j+1)))
    rw [a,b]
    unfold mark
    (repeat' split) <;> omega
  have r₁ := pref_mono (f := fun _ => 1) (k+1) hr₁
  have r₂ := pref_mono (f := fun _ => 1) (k+1) hr₂
  rw [pref_one, pref_add, pref_add] at r₁ r₂
  have pick (b : Nat) (good : 2 ≤ pref (g b) (k+1)) :
      ∃ i j, i < j ∧ j ≤ k ∧ Feasible ks b i ∧ Feasible ks b j := by
    rcases two_indices (Feasible ks b) (k+1) with h | ⟨h,_⟩ | ⟨i,j,hij,hj,hiP,hjP⟩
    · change pref (g b) (k+1) = 0 at h
      omega
    · change pref (g b) (k+1) = 1 at h
      omega
    · exact ⟨i,j,hij,by omega,hiP,hjP⟩
  by_cases h : 2 ≤ pref (g 1) (k+1)
  · obtain ⟨i,j,hij,hj,hiP,hjP⟩ := pick 1 h
    exact ⟨1,i,j,Or.inl rfl,hij,hj,hiP,hjP⟩
  · have h₂ : 2 ≤ pref (g 2) (k+1) := by unfold Below at hh; omega
    obtain ⟨i,j,hij,hj,hiP,hjP⟩ := pick 2 h₂
    exact ⟨2,i,j,Or.inr rfl,hij,hj,hiP,hjP⟩

end BranchCounting

export BranchCounting (manyFeasible)

theorem branchCount (ks : List Nat) (hk : 3 ≤ ks.length) :
    ∃ b j₁ j₂ : Nat, (b = 1 ∨ b = 2) ∧ j₁ < j₂ ∧ j₂ ≤ ks.length ∧
      Feasible ks b j₁ ∧ Feasible ks b j₂ :=
  BranchCounting.manyFeasible ks hk

end Formal22
