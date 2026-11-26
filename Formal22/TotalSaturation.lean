import Formal22.HostAssignment

/-! Saturating available vertex and edge increments at a stage of the
Deng–Qiu construction. The sum of all remaining deficits strictly decreases
whenever a legal vertex or edge can still be increased. -/

namespace Formal22.Total
open Graph

variable {n : Nat}

noncomputable def spent (V : Fin n → Prop) (H : Fin n → Fin n → Prop) (u : Fin n) : Nat := by
  classical exact (if V u then 1 else 0) + Finite.card (H u)

theorem spent_mono {V W : Fin n → Prop} {H K : Fin n → Fin n → Prop}
    (vertices : ∀ u, V u → W u) (edges : ∀ u v, H u v → K u v) (u : Fin n) :
    spent V H u ≤ spent W K u := by
  classical
  have le := Finite.card_mono (edges u)
  by_cases h : V u
  · simp [spent,h,vertices u h,le]
  · by_cases w : W u <;> simp [spent,h,w] <;> omega

structure BoundedState (G : Simple n) (A : Fin n → Prop) (d : Fin n → Nat)
    (V : Fin n → Prop) (H : Fin n → Fin n → Prop) : Prop where
  vertexAllowed : ∀ u, V u → A u
  symm : ∀ u v, H u v → H v u
  edge : ∀ u v, H u v → G.adj u v = true
  sourceAllowed : ∀ u v, H u v → A u
  cap : ∀ u, spent V H u ≤ d u

variable {G : Simple n} {A V : Fin n → Prop} {d : Fin n → Nat} {H : Fin n → Fin n → Prop}

theorem spent_at_new_vertex (u : Fin n) (light : ¬V u) :
    spent (fun x => V x ∨ x=u) H u = spent V H u + 1 := by
  classical simp [spent,light,Nat.add_comm]

theorem BoundedState.addVertex (h : BoundedState G A d V H) (u : Fin n)
    (au : A u) (light : ¬V u) (room : spent V H u < d u) :
    BoundedState G A d (fun x => V x ∨ x=u) H := by
  classical
  refine ⟨fun x hx => hx.elim (h.vertexAllowed x) (fun e => e ▸ au),
    h.symm,h.edge,h.sourceAllowed,?_⟩
  intro x
  by_cases ex : x=u
  · subst x
    rw [spent_at_new_vertex u light]
    omega
  · simpa [spent,ex] using h.cap x

/-- Add both orientations of a single undirected edge. -/
def insertEdge (H : Fin n → Fin n → Prop) (u v x y : Fin n) : Prop :=
  H x y ∨ (x=u ∧ y=v) ∨ (x=v ∧ y=u)

theorem spent_at_new_edge (V : Fin n → Prop) (u v : Fin n) (diff : u ≠ v)
    (light : ¬H u v) : spent V (insertEdge H u v) u = spent V H u + 1 := by
  classical
  have row : Finite.card (insertEdge H u v u) = Finite.card (H u) + 1 := by
    calc
      _ = Finite.card (fun y => H u y ∨ y=v) :=
        Finite.card_congr fun y => by simp [insertEdge,diff]
      _ = Finite.card (H u) + Finite.card (fun y => y=v) :=
        Finite.card_union _ _ (fun _ hy eq => light (eq ▸ hy))
      _ = _ := by rw [Finite.card_singleton]
  simp [spent,row,Nat.add_assoc]

theorem BoundedState.addEdge (h : BoundedState G A d V H) (u v : Fin n)
    (au : A u) (av : A v) (adj : G.adj u v = true) (light : ¬H u v)
    (ru : spent V H u < d u) (rv : spent V H v < d v) :
    BoundedState G A d V (insertEdge H u v) := by
  classical
  have diff : u ≠ v := by intro e; subst v; simp [G.loopless] at adj
  have flip : insertEdge H u v = insertEdge H v u := by
    funext x y
    exact propext (by simp [insertEdge, or_comm])
  refine ⟨h.vertexAllowed, ?_, ?_, ?_, ?_⟩
  · intro x y e
    rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl (h.symm _ _ e)
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · intro x y e
    rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.edge _ _ e
    · exact adj
    · rwa [G.symm]
  · intro x y e
    rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.sourceAllowed _ _ e
    · exact au
    · exact av
  · intro x
    by_cases xu : x=u
    · subst x
      rw [spent_at_new_edge V u v diff light]
      omega
    by_cases xv : x=v
    · subst x
      rw [flip,spent_at_new_edge V v u diff.symm (fun hv => light (h.symm _ _ hv))]
      omega
    have row : insertEdge H u v x = H x := by funext y; simp [insertEdge,xu,xv]
    simpa [spent,row] using h.cap x

private theorem sum_le (f g : Fin n → Nat) (le : ∀x,f x ≤ g x) :
    (List.ofFn f).sum ≤ (List.ofFn g).sum := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simpa only [List.ofFn_succ,List.sum_cons] using Nat.add_le_add (le 0)
      (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => le i.succ))

private theorem sum_lt (f g : Fin n → Nat) (le : ∀x,f x ≤ g x) (x : Fin n)
    (strict : f x < g x) : (List.ofFn f).sum < (List.ofFn g).sum := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    simp only [List.ofFn_succ,List.sum_cons]
    refine Fin.cases (motive := fun x => f x < g x → _) ?_ (fun i => ?_) x strict
    · intro lt
      have h := sum_le (fun i => f i.succ) (fun i => g i.succ) (fun i => le i.succ)
      omega
    · intro lt
      have h := ih (fun j => f j.succ) (fun j => g j.succ) (fun j => le j.succ) i lt
      have h0 := le 0
      omega

private noncomputable def deficit (d : Fin n → Nat) (V : Fin n → Prop) (H : Fin n → Fin n → Prop) :
    Nat := (List.ofFn (fun u => d u-spent V H u)).sum

private theorem improves {W : Fin n → Prop} {K : Fin n → Fin n → Prop}
    (new : BoundedState G A d W K) (vertices : ∀ u, V u → W u) (edges : ∀ u v,H u v → K u v)
    (x : Fin n) (strict : spent V H x < spent W K x) : deficit d W K < deficit d V H := by
  apply sum_lt _ _ _ x
  · have h := new.cap x
    omega
  · intro v
    have h := spent_mono vertices edges v
    omega

private theorem least (P : Nat → Prop) (j : Nat) (h : P j) :
    ∃ i, P i ∧ ∀ z, P z → i ≤ z := by
  classical
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases ex : ∃ i,i<j ∧ P i
    · obtain ⟨i,ij,pi⟩ := ex
      exact ih i ij pi
    · exact ⟨j,h,fun i pi => by
        apply Classical.byContradiction
        intro h
        exact ex ⟨i,by omega,pi⟩⟩

theorem saturate (G : Simple n) (A : Fin n → Prop) (d : Fin n → Nat)
    (V : Fin n → Prop) (H : Fin n → Fin n → Prop) (h : BoundedState G A d V H) :
    ∃ W K, BoundedState G A d W K ∧ (∀u,V u → W u) ∧ (∀u v,H u v → K u v) ∧
      (∀u,A u → spent W K u < d u → W u) ∧
      (∀u v,A u → A v → spent W K u < d u → spent W K v < d v → G.adj u v = true → K u v) := by
  classical
  let P := fun j => ∃ W K, BoundedState G A d W K ∧ (∀u,V u → W u) ∧ (∀u v,H u v → K u v) ∧
    deficit d W K = j
  obtain ⟨_,⟨W,K,bw,vw,hk,rfl⟩,minim⟩ := least P (deficit d V H)
    ⟨V,H,h,fun _ a => a,fun _ _ a => a,rfl⟩
  refine ⟨W,K,bw,vw,hk,?_,?_⟩
  · intro u au room
    apply Classical.byContradiction
    intro light
    have new := bw.addVertex u au light room
    have le := minim _ ⟨_,_,new,fun x hx => Or.inl (vw x hx),hk,rfl⟩
    have step := spent_at_new_vertex (H := K) u light
    have lt := improves new (fun _ x => Or.inl x) (fun _ _ x => x) u (by omega : spent W K u < _)
    omega
  · intro u v au av ru rv adj
    apply Classical.byContradiction
    intro light
    have new := bw.addEdge u v au av adj light ru rv
    have le := minim _ ⟨_,_,new,vw,fun x y he => Or.inl (hk x y he),rfl⟩
    have diff : u ≠ v := by intro e; subst v; simp [G.loopless] at adj
    have step := spent_at_new_edge W u v diff light
    have lt := improves new (fun _ x => x) (fun _ _ x => Or.inl x) u (by omega : spent W K u < _)
    omega

end Formal22.Total
