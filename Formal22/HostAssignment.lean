import Formal22.RedMatching

/-! Finite Hall assignment and the maximum-independent-set exchange for equal-score
layers. All sets in this module are predicates on numbered vertices. -/
namespace Formal22.Graph

namespace Finite

private def sumSites : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + sumSites (n := n) (fun i => f i.succ)

private theorem sum_mono {n} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumSites f ≤ sumSites g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (h 0) (ih _ _ (fun i => h i.succ))

private theorem sum_add {n} (f g : Fin n → Nat) :
    sumSites (fun i => f i + g i) = sumSites f + sumSites g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f 0 + g 0 + sumSites (fun i : Fin n => f i.succ + g i.succ) = _
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    change _ = (f 0 + sumSites (fun i : Fin n => f i.succ)) + (g 0 + sumSites (fun i : Fin n => g i.succ))
    omega

/-- Number of vertices satisfying a predicate, each vertex counted exactly once. -/
noncomputable def card {n} (p : Fin n → Prop) : Nat := by
  classical exact sumSites (fun i => if p i then 1 else 0)

theorem card_congr {n} {p q : Fin n → Prop} (h : ∀ i, p i ↔ q i) : card p = card q := by
  have : p = q := funext fun i => propext (h i)
  rw [this]

theorem card_mono {n} {p q : Fin n → Prop} (h : ∀ i, p i → q i) : card p ≤ card q := by
  classical
  unfold card
  apply sum_mono
  intro i
  by_cases hp : p i
  · simp [hp,h i hp]
  · simp [hp]

theorem card_union {n} (p q : Fin n → Prop) (d : ∀ i, p i → ¬q i) :
    card (fun i => p i ∨ q i) = card p + card q := by
  classical
  unfold card
  rw [← sum_add]
  congr 1
  funext i
  by_cases hp : p i
  · simp [hp, d i hp]
  · simp [hp]

theorem card_split {n} (p q : Fin n → Prop) (sub : ∀ i, q i → p i) :
    card (fun i => p i ∧ ¬q i) + card q = card p := by
  classical
  rw [← card_union _ _ (fun _ h => h.2)]
  apply card_congr
  intro i
  by_cases h : q i
  · simp [h,sub i h]
  · simp [h]

private theorem sum_zero (n : Nat) : sumSites (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [sumSites] using ih

theorem card_empty {n} {p : Fin n → Prop} (empty : ∀ i, ¬p i) : card p = 0 := by
  classical
  simpa [card,empty] using sum_zero n

theorem card_singleton {n} (u : Fin n) : card (fun v => v = u) = 1 := by
  classical
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    refine Fin.cases ?_ (fun y => ?_) u
    · simp [card,sumSites,Fin.succ_ne_zero,sum_zero]
    · have h := ih y
      simp [card,sumSites,(Fin.succ_ne_zero y).symm] at h ⊢
      refine Eq.trans ?_ h
      congr 1
      funext i
      by_cases e : i = y <;> simp [e]

theorem card_pos {n} {p : Fin n → Prop} {u : Fin n} (hu : p u) : 0 < card p := by
  have h := card_mono (p := fun i => i = u) (q := p) (fun _ e => e ▸ hu)
  rw [card_singleton] at h
  exact h

theorem card_strict {n} {p q : Fin n → Prop} (sub : ∀ i, p i → q i)
    (w : ∃ i, q i ∧ ¬p i) : card p < card q := by
  rcases w with ⟨i,hi⟩
  have pos := card_pos (p := fun u => q u ∧ ¬p u) hi
  have h := card_split q p sub
  omega

private def neigh {n} (r : Fin n → Fin n → Prop) (p : Fin n → Prop) (v : Fin n) : Prop :=
  ∃ u, p u ∧ r u v

private def Assignment {n} (p : Fin n → Prop) (r : Fin n → Fin n → Prop) : Prop :=
  ∃ f : Fin n → Fin n, (∀ u, p u → r u (f u)) ∧
    ∀ u v, p u → p v → f u = f v → u = v

private theorem joinAssignments {n} {p split : Fin n → Prop} {r : Fin n → Fin n → Prop}
    (f g : Fin n → Fin n)
    (first : ∀ x, p x → split x → r x (f x))
    (second : ∀ x, p x → ¬split x → r x (g x))
    (injf : ∀ x y, p x → split x → p y → split y → f x = f y → x = y)
    (injg : ∀ x y, p x → ¬split x → p y → ¬split y → g x = g y → x = y)
    (apart : ∀ x y, p x → split x → p y → ¬split y → f x ≠ g y) : Assignment p r := by
  classical
  refine ⟨fun x => if split x then f x else g x, ?_, ?_⟩
  · intro x hx
    by_cases h : split x
    · simpa [h] using first x hx h
    · simpa [h] using second x hx h
  · intro x y hx hy eq
    by_cases a : split x <;> by_cases b : split y <;> simp [a,b] at eq
    · exact injf x y hx a hy b eq
    · exact False.elim (apart x y hx a hy b eq)
    · exact False.elim (apart y x hy b hx a eq.symm)
    · exact injg x y hx a hy b eq

private theorem hall_induction {n : Nat} (m : Nat) (p : Fin n → Prop) (r : Fin n → Fin n → Prop)
    (hm : card p = m)
    (hall : ∀ q : Fin n → Prop, (∀ i, q i → p i) → card q ≤ card (neigh r q)) :
    Assignment p r := by
  classical
  induction m using Nat.strongRecOn generalizing p r with
  | ind m ih =>
    by_cases nonempty : ∃ i, p i
    case neg =>
      exact ⟨id, fun i hi => False.elim (nonempty ⟨i,hi⟩), fun _ _ _ _ e => e⟩
    obtain ⟨u,hu⟩ := nonempty
    by_cases tight : ∃ q : Fin n → Prop, (∀ i, q i → p i) ∧ (∃ i, q i) ∧
          (∃ i, p i ∧ ¬q i) ∧ card q = card (neigh r q)
    · obtain ⟨q,sub,⟨u',hu'⟩,outside,heq⟩ := tight
      let rest := fun i => p i ∧ ¬q i
      let free := fun i j => r i j ∧ ¬neigh r q j
      have qsmall : card q < m := hm ▸ card_strict sub outside
      have rsmall : card rest < m := by
        rw [← hm]
        exact card_strict (fun _ h => h.1)
          ⟨u', sub u' hu', fun h => h.2 hu'⟩
      obtain ⟨f,hf,fixf⟩ := ih (card q) qsmall q r rfl (fun a ha => hall a (fun i h => sub i (ha i h)))
      have hallRest (t : Fin n → Prop) (st : ∀ i, t i → rest i) :
          card t ≤ card (neigh free t) := by
        have cij := hall (fun i => q i ∨ t i)
          (fun i h => h.elim (sub i) (fun ht => (st i ht).1))
        rw [card_union q t (fun i hq ht => (st i ht).2 hq)] at cij
        have eqN : card (neigh r (fun i => q i ∨ t i)) =
            card (neigh r q) + card (neigh free t) := by
          rw [← card_union (neigh r q) (neigh free t)
            (fun _ hleft ⟨_,_,_,hnot⟩ => hnot hleft)]
          apply card_congr
          intro v
          constructor
          · rintro ⟨a,ha,hav⟩
            by_cases hq : neigh r q v
            · exact Or.inl hq
            · rcases ha with h | h
              · exact False.elim (hq ⟨a,h,hav⟩)
              · exact Or.inr ⟨a,h,hav,hq⟩
          · rintro (⟨a,ha,har⟩ | ⟨a,ha,har,_⟩)
            · exact ⟨a,Or.inl ha,har⟩
            · exact ⟨a,Or.inr ha,har⟩
        omega
      obtain ⟨g,hg,fixg⟩ := ih (card rest) rsmall rest free rfl hallRest
      apply joinAssignments (split := q) f g
      · exact fun x _ h => hf x h
      · exact fun x hx h => (hg x ⟨hx,h⟩).1
      · exact fun x y _ hx _ hy => fixf x y hx hy
      · exact fun x y hx nx hy ny => fixg x y ⟨hx,nx⟩ ⟨hy,ny⟩
      · intro x y _ hx hy ny eq
        exact (hg y ⟨hy,ny⟩).2 (eq ▸ (show neigh r q (f x) from ⟨x,hx,hf x hx⟩))
    · have owner : ∃ j, r u j := by
        apply Classical.byContradiction
        intro no
        have he : ∀ j, ¬ r u j := fun j h => no ⟨j,h⟩
        let single := fun i => i = u
        have a := hall single (fun i h => h ▸ hu)
        have z : card (neigh r single) = 0 := card_empty (fun v ⟨i,hi,hiv⟩ => he v (hi ▸ hiv))
        have one := card_singleton u
        change card single = 1 at one
        omega
      obtain ⟨v,hv⟩ := owner
      let rest := fun i => p i ∧ i ≠ u
      let free := fun i j => r i j ∧ j ≠ v
      have rsmall : card rest < m := by
        rw [← hm]
        exact card_strict (fun _ h => h.1) ⟨u,hu,fun h => h.2 rfl⟩
      have hallRest (t : Fin n → Prop) (st : ∀ i, t i → rest i) :
          card t ≤ card (neigh free t) := by
        by_cases ht : ∃ a, t a
        case neg =>
          rw [card_empty (fun i hi => ht ⟨i,hi⟩)]
          exact Nat.zero_le _
        have sub : ∀ i, t i → p i := fun i hi => (st i hi).1
        have old := hall t sub
        have strict : card t ≠ card (neigh r t) := fun e =>
          tight ⟨t,sub,ht,⟨u,hu,fun h => (st u h).2 rfl⟩,e⟩
        have upper : card (neigh r t) ≤ card (neigh free t) + 1 := by
          have hsplit := card_union (neigh free t) (fun i => i = v)
            (fun _ ⟨_,_,_,hn⟩ e => hn e)
          rw [card_singleton] at hsplit
          rw [← hsplit]
          apply card_mono
          rintro y ⟨i,hi,hiy⟩
          by_cases e : y = v
          · exact Or.inr e
          · exact Or.inl ⟨i,hi,hiy,e⟩
        omega
      obtain ⟨g,hg,fixg⟩ := ih (card rest) rsmall rest free rfl hallRest
      apply joinAssignments (split := fun i => i = u) (fun _ => v) g
      · exact fun i _ e => e ▸ hv
      · exact fun i h ne => (hg i ⟨h,ne⟩).1
      · exact fun i j _ ei _ ej _ => ei.trans ej.symm
      · exact fun i j hi ei hj ej => fixg i j ⟨hi,ei⟩ ⟨hj,ej⟩
      · exact fun _ j _ _ hj ej => Ne.symm (hg j ⟨hj,ej⟩).2

/-- A finite version of Hall's marriage theorem for predicates on numbered vertices. -/
theorem hall {n : Nat} (p : Fin n → Prop) (r : Fin n → Fin n → Prop)
    (counts : ∀ q : Fin n → Prop, (∀ i, q i → p i) →
      card q ≤ card (fun v => ∃ u, q u ∧ r u v)) :
    ∃ f : Fin n → Fin n, (∀ u, p u → r u (f u)) ∧
      ∀ u v, p u → p v → f u = f v → u = v :=
  hall_induction (card p) p r rfl counts

end Finite

/-- Independence is expressed in the adjacency relation of the original graph. -/
def Independent {n} (G : Simple n) (S : Fin n → Prop) : Prop :=
  ∀ u v, S u → S v → G.adj u v = false

def MaximumIndependent {n} (G : Simple n) (X : Fin n → Prop) : Prop :=
  Independent G X ∧ ∀ S, Independent G S → Finite.card S ≤ Finite.card X

/-- An independent set of clients disjoint from a maximum independent set has
at least as many neighbors there as it has vertices, including on each subset. -/
theorem independent_neighbour_bound {n} (G : Simple n) {X T : Fin n → Prop}
    (maxX : MaximumIndependent G X) (indT : Independent G T)
    (dis : ∀ i, T i → ¬ X i) :
    Finite.card T ≤ Finite.card (fun v => ∃ u, T u ∧ X v ∧ G.adj u v = true) := by
  classical
  let N := fun v => ∃ u, T u ∧ X v ∧ G.adj u v = true
  let stay := fun v => X v ∧ ¬N v
  have subN : ∀ i, N i → X i := fun _ ⟨_,_,h,_⟩ => h
  have apart : ∀ i, stay i → ¬T i := fun i h ht => dis i ht h.1
  have cross : ∀ i j, T i → stay j → G.adj i j = false := by
    intro i j hi hj
    cases e : G.adj i j with
    | false => rfl
    | true => exact False.elim (hj.2 ⟨i,hi,hj.1,e⟩)
  have good : Independent G (fun v => stay v ∨ T v) := by
    rintro i j (hi|hi) (hj|hj)
    · exact maxX.1 i j hi.1 hj.1
    · exact (G.symm i j).trans (cross j i hj hi)
    · exact cross i j hi hj
    · exact indT i j hi hj
  have hc := maxX.2 _ good
  rw [Finite.card_union stay T apart] at hc
  have split : Finite.card stay + Finite.card N = Finite.card X :=
    Finite.card_split X N subN
  change Finite.card T ≤ Finite.card N
  omega

/-- Choose one X-neighbor for every U-vertex; at each host the scores of its
assigned clients are pairwise distinct. No hypotheses are imposed on edges
outside U, apart from X being maximum independent in the original graph. -/
theorem layerHostAssignment {n} (G : Simple n) (X U : Fin n → Prop)
    (score : Fin n → Nat) (maxX : MaximumIndependent G X)
    (dis : ∀ i, U i → ¬ X i)
    (proper : ∀ u v, U u → U v → G.adj u v = true → score u ≠ score v) :
    ∃ host : Fin n → Fin n, (∀ u, U u → X (host u) ∧ G.adj u (host u) = true) ∧
      ∀ u v, U u → U v → host u = host v → score u = score v → u = v := by
  classical
  let layer := fun t i => U i ∧ score i = t
  let r := fun u v => X v ∧ G.adj u v = true
  have perLayer (t : Nat) : ∃ f : Fin n → Fin n, (∀ u, layer t u → r u (f u)) ∧
      ∀ u v, layer t u → layer t v → f u = f v → u = v := by
    apply Finite.hall
    intro q sub
    apply independent_neighbour_bound G maxX
    · intro i j hi hj
      obtain ⟨hui,hti⟩ := sub i hi
      obtain ⟨huj,htj⟩ := sub j hj
      cases e : G.adj i j with
      | false => rfl
      | true => exact False.elim (proper i j hui huj e (hti.trans htj.symm))
    · exact fun i h => dis i (sub i h).1
  let f := fun t => Classical.choose (perLayer t)
  have ok := fun t => Classical.choose_spec (perLayer t)
  refine ⟨fun u => f (score u) u, fun u hu => (ok (score u)).1 u ⟨hu,rfl⟩, ?_⟩
  intro u v hu hv hhost heq
  change f (score u) u = f (score v) v at hhost
  rw [← heq] at hhost
  exact (ok (score u)).2 u v ⟨hu,rfl⟩ ⟨hv,heq.symm⟩ hhost

/-- The same choice satisfies the matching criterion of `equalSpokes_match`. -/
theorem layerHostSpokesMatch {n} (G : Simple n) (X U : Fin n → Prop)
    (score : Fin n → Nat) (maxX : MaximumIndependent G X)
    (dis : ∀ i, U i → ¬X i)
    (proper : ∀ u v, U u → U v → G.adj u v = true → score u ≠ score v) :
    ∃ host : Fin n → Fin n, (∀ u, U u → X (host u) ∧ G.adj u (host u) = true) ∧
      IsMatching (fun v u => Spoke U host v u ∧ score v = score u) := by
  obtain ⟨host,allowed,hinj⟩ := layerHostAssignment G X U score maxX dis proper
  exact ⟨host, allowed, equalSpokes_match U host score
    (fun u hu h => dis _ h (allowed u hu).1) hinj⟩

end Formal22.Graph
