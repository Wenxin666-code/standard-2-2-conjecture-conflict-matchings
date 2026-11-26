import Formal22.RedMatching

/-! A symmetric Boolean matrix records which edges receive odd weight.
A walk in the subgraph of adjustable edges changes only its endpoints'
sum parities. An even list of required changes can therefore be realised.
Entries off the adjustable graph, including previously assigned edges, stay fixed. -/
namespace Formal22.Parity

def sumBits {n : Nat} (f : Fin n → Bool) : Bool :=
  (List.ofFn f).foldr Bool.xor false

private theorem sumBits_succ {n : Nat} (f : Fin (n+1) → Bool) :
    sumBits f = (f 0 ^^ sumBits (fun j => f j.succ)) := by
  simp [sumBits, List.ofFn_succ]

private theorem toggle_coordinate {n : Nat} (f : Fin n → Bool) (j : Fin n) :
    sumBits (fun i => if i = j then !f i else f i) = !sumBits f := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [sumBits_succ, Fin.succ_ne_zero, Bool.not_xor]
    · rw [sumBits_succ, sumBits_succ]
      simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte, Fin.succ_inj]
      rw [ih (fun i => f i.succ) j, Bool.xor_not]

abbrev Bits (n : Nat) := Fin n → Fin n → Bool

def Symmetric {n : Nat} (w : Bits n) := ∀ i j, w i j = w j i

def flip {n : Nat} (w : Bits n) (a b x y : Fin n) : Bool :=
  if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then !w x y else w x y

private theorem flip_symm {n : Nat} {w : Bits n} (hw : Symmetric w) (a b : Fin n) :
    Symmetric (flip w a b) := by
  intro x y
  have q : ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ↔
      ((y = a ∧ x = b) ∨ (y = b ∧ x = a)) := by simp only [and_comm (a := x = a), and_comm (a := x = b), or_comm]
  simp only [flip, hw x y, q]

private theorem flip_row {n : Nat} (w : Bits n) {a b : Fin n} (hne : a ≠ b) (v : Fin n) :
    sumBits (flip w a b v) =
      ((sumBits (w v) ^^ decide (v = a)) ^^ decide (v = b)) := by
  by_cases ha : v = a
  · subst v
    change sumBits (fun i => flip w a b a i) = _
    simpa [flip, hne, Bool.xor_true, Bool.xor_false] using toggle_coordinate (w a) b
  by_cases hb : v = b
  · subst v
    change sumBits (fun i => flip w a b b i) = _
    simpa [flip, Ne.symm hne, Bool.xor_true, Bool.xor_false] using toggle_coordinate (w b) a
  · change sumBits (fun i => flip w a b v i) = _
    simp [flip, ha, hb, Bool.xor_false]

inductive Walk {V : Type} (R : V → V → Prop) : V → V → Prop where
  | nil (a) : Walk R a a
  | snoc {a b c} : Walk R a b → R b c → Walk R a c

/-- Changes only along adjustable edges; the initial matrix need not be uniform. -/
theorem switch_walk {n : Nat} {R : Fin n → Fin n → Prop}
    (rs : ∀ x y, R x y → R y x) (rl : ∀ x, ¬ R x x)
    {a b : Fin n} (walk : Walk R a b) (w : Bits n) (hw : Symmetric w) :
    ∃ t : Bits n, Symmetric t ∧ (∀ x y, ¬ R x y → t x y = w x y) ∧
      ∀ v, sumBits (t v) = ((sumBits (w v) ^^ decide (v = a)) ^^ decide (v = b)) := by
  induction walk with
  | nil =>
    refine ⟨w, hw, fun _ _ _ => rfl, ?_⟩
    intro v
    by_cases e : v = a <;> simp [e, Bool.xor_true, Bool.xor_false]
  | @snoc b c path edge ih =>
    obtain ⟨t, sym, keep, par⟩ := ih
    have ne : b ≠ c := fun h => rl c (h ▸ edge)
    refine ⟨flip t b c, flip_symm sym b c, ?_, ?_⟩
    · intro x y locked
      have no : ¬ ((x = b ∧ y = c) ∨ (x = c ∧ y = b)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact locked edge
        · exact locked (rs _ _ edge)
      simpa [flip, no] using keep x y locked
    · intro v
      rw [flip_row t ne, par]
      cases decide (v = b) <;> simp [Bool.xor_false, Bool.xor_true]

def hits {n : Nat} (v : Fin n) : List (Fin n) → Bool
  | [] => false
  | a :: xs => decide (v = a) ^^ hits v xs

/-- Pair successive entries of an even list and switch along connecting walks.
Repeated vertices are allowed and cancel according to their multiplicity. -/
theorem realise_even_within {n : Nat} {R : Fin n → Fin n → Prop}
    (rs : ∀ x y, R x y → R y x) (rl : ∀ x, ¬ R x x)
    (vs : List (Fin n)) (connected : ∀ a ∈ vs, ∀ b ∈ vs, Walk R a b)
    (even : vs.length % 2 = 0) (w : Bits n) (hw : Symmetric w) :
    ∃ t : Bits n, Symmetric t ∧ (∀ x y, ¬ R x y → t x y = w x y) ∧
      ∀ v, sumBits (t v) = (sumBits (w v) ^^ hits v vs) := by
  match vs with
  | [] => exact ⟨w, hw, fun _ _ _ => rfl, fun v => (Bool.xor_false _).symm⟩
  | [a] => simp at even
  | a :: b :: tail =>
    have ev : tail.length % 2 = 0 := by simp at even; omega
    obtain ⟨u, sym, keep, changes⟩ := switch_walk rs rl (connected a (by simp) b (by simp)) w hw
    have reach (x) (hx : x ∈ tail) (y) (hy : y ∈ tail) :=
      connected x (by simp [hx]) y (by simp [hy])
    obtain ⟨t, sym', keep', changes'⟩ := realise_even_within rs rl tail reach ev u sym
    refine ⟨t, sym', fun x y h => (keep' x y h).trans (keep x y h), ?_⟩
    intro v
    simp only [changes', changes, hits, Bool.xor_assoc]
termination_by vs.length

private theorem hits_iff_mem {n : Nat} (v : Fin n) (xs : List (Fin n)) (h : xs.Nodup) :
    hits v xs = decide (v ∈ xs) := by
  induction xs with
  | nil => simp [hits]
  | cons a tail ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    by_cases hv : v = a
    · subst v
      simp [hits, ih ht, hn, Bool.true_xor]
    · simp [hits, ih ht, hv, Bool.false_xor]

private theorem vertices_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.finRange_succ]
    apply List.nodup_cons.mpr
    constructor
    · simp [List.mem_map, Fin.succ_ne_zero]
    · exact ih.map Fin.succ (fun _ _ h e => h (Fin.succ_inj.mp e))

def disagreements {n : Nat} (init : Bits n) (target : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter (fun v => sumBits (init v) != target v)

/-- Realise a specified parity at each vertex. All initially fixed entries are preserved. -/
theorem realise_targets {n : Nat} {R : Fin n → Fin n → Prop}
    (rs : ∀ x y, R x y → R y x) (rl : ∀ x, ¬ R x x)
    (w : Bits n) (hw : Symmetric w) (target : Fin n → Bool)
    (connected : ∀ a ∈ disagreements w target, ∀ b ∈ disagreements w target, Walk R a b)
    (even : (disagreements w target).length % 2 = 0) :
    ∃ t : Bits n, Symmetric t ∧ (∀ x y, ¬ R x y → t x y = w x y) ∧
      ∀ v, sumBits (t v) = target v := by
  obtain ⟨t, hs, hk, hp⟩ := realise_even_within rs rl _ connected even w hw
  refine ⟨t, hs, hk, fun v => ?_⟩
  have mem : v ∈ List.finRange n := List.mem_ofFn.mpr ⟨v,rfl⟩
  have nd : (disagreements w target).Nodup := (vertices_nodup n).filter _
  rw [hp v, hits_iff_mem _ _ nd]
  simp only [disagreements, List.mem_filter, mem, true_and]
  cases sumBits (w v) <;> cases target v <;> decide

private theorem parity_add (a b : Nat) :
    decide ((a+b)%2=1) = (decide (a%2=1) ^^ decide (b%2=1)) := by
  by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;>
    simp [ha, hb] <;> omega

private theorem parity_sum {n : Nat} (f : Fin n → Nat) :
    decide ((List.ofFn f).sum % 2 = 1) = sumBits (fun i => decide (f i % 2 = 1)) := by
  induction n with
  | zero => simp [sumBits]
  | succ n ih =>
    rw [sumBits_succ, List.ofFn_succ, List.sum_cons, parity_add, ih (fun i => f i.succ)]

/-- Edge weights measured on the original graph, with true encoding weight 1. -/
def weightedDegree {n : Nat} (G : Graph.Simple n) (w : Bits n) (v : Fin n) : Nat :=
  (List.ofFn (n := n) fun u => if G.adj v u then (if w v u then 1 else 2) else 0).sum

theorem weightedDegree_parity {n : Nat} (G : Graph.Simple n) (w : Bits n)
    (zeroOff : ∀ v u, G.adj v u = false → w v u = false) (v : Fin n) :
    decide (weightedDegree G w v % 2 = 1) = sumBits (w v) := by
  unfold weightedDegree
  rw [parity_sum]
  congr 1
  funext u
  cases e : G.adj v u with
  | false => simp [zeroOff v u e]
  | true => cases w v u <;> decide

/-- The parity step used for the adjustable connected subgraph in Lemma 2.2;
`free` edges may change and every other weight retains its initial value. -/
theorem realise_weighted_targets {n : Nat} (G : Graph.Simple n)
    (free : Fin n → Fin n → Prop) (rs : ∀ x y, free x y → free y x)
    (within : ∀ x y, free x y → G.adj x y = true)
    (w : Bits n) (sym : Symmetric w) (zeroOff : ∀ x y, G.adj x y = false → w x y = false)
    (target : Fin n → Bool)
    (connected : ∀ a ∈ disagreements w target, ∀ b ∈ disagreements w target, Walk free a b)
    (even : (disagreements w target).length % 2 = 0) :
    ∃ t : Bits n, Symmetric t ∧ (∀ x y, ¬free x y → t x y = w x y) ∧
      ∀ v, decide (weightedDegree G t v % 2 = 1) = target v := by
  have rl (x : Fin n) (h : free x x) : False := by
    have e := within x x h
    simp [G.loopless] at e
  obtain ⟨t, hs, hk, hp⟩ := realise_targets rs rl w sym target connected even
  refine ⟨t, hs, hk, fun v => ?_⟩
  have z (x y : Fin n) (absent : G.adj x y = false) : t x y = false := by
    have no : ¬free x y := fun h => by have := within x y h; simp [absent] at this
    rw [hk x y no, zeroOff x y absent]
  rw [weightedDegree_parity G t z, hp]

private theorem sumBits_xor {n : Nat} (f g : Fin n → Bool) :
    sumBits (fun i => f i ^^ g i) = (sumBits f ^^ sumBits g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumBits_succ, sumBits_succ f, sumBits_succ g, ih (fun i => f i.succ) (fun i => g i.succ)]
    cases f 0 <;> cases g 0 <;> cases sumBits (fun i => f i.succ) <;>
      cases sumBits (fun i => g i.succ) <;> decide

/-- The parity of the number of odd row sums vanishes for symmetric loopless incidences. -/
theorem handshaking {n : Nat} (w : Bits n) (hs : Symmetric w) (diag : ∀ x, w x x = false) :
    sumBits (fun v => sumBits (w v)) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumBits_succ, sumBits_succ (w 0), diag, Bool.false_xor]
    have split : (fun i : Fin n => sumBits (w i.succ)) =
        (fun i => w i.succ 0 ^^ sumBits (fun j : Fin n => w i.succ j.succ)) :=
      funext (fun i => sumBits_succ _)
    rw [split, sumBits_xor, ih (fun i j : Fin n => w i.succ j.succ)
      (fun i j => hs _ _) (fun i => diag _), Bool.xor_false]
    have eq : (fun i : Fin n => w i.succ 0) = (fun i => w 0 i.succ) := funext (fun _ => hs _ _)
    rw [eq, Bool.xor_self]

private theorem filterParity {α : Type} (f : α → Bool) (xs : List α) :
    decide ((xs.filter f).length % 2 = 1) = (xs.map f).foldr Bool.xor false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : f x with
    | false => simpa [e, Bool.false_xor] using ih
    | true =>
      simp only [List.filter_cons, e, ↓reduceIte, List.length_cons, List.map_cons,
        List.foldr_cons, Bool.true_xor]
      rw [← ih]
      by_cases h : (List.filter f xs).length % 2 = 1 <;> simp [h] <;> omega

theorem disagreements_even {n : Nat} (w : Bits n) (hs : Symmetric w) (diag : ∀ x, w x x = false)
    (target : Fin n → Bool) (he : sumBits target = false) : (disagreements w target).length % 2 = 0 := by
  let f := fun i => (sumBits (w i) ^^ target i)
  have count := filterParity f (List.finRange n)
  have mapped : (List.finRange n).map f = List.ofFn f := by
    apply List.ext_getElem <;> simp [List.finRange]
  rw [mapped] at count
  change decide ((disagreements w target).length % 2 = 1) = sumBits f at count
  dsimp [f] at count
  rw [sumBits_xor, handshaking w hs diag, he] at count
  simp at count
  omega

/-- Flipping one vertex in an odd shore makes the prescribed parity globally admissible. -/
theorem flip_target_even {n : Nat} (side : Fin n → Bool) (h : Fin n) (odd : sumBits side = true) :
    sumBits (fun v => if v = h then !side v else side v) = false := by
  rw [toggle_coordinate, odd]
  rfl

end Formal22.Parity
