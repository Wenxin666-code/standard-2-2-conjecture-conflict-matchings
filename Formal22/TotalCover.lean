import Formal22.HostAssignment

/-! The star-covering lemma of Deng and Qiu, arXiv:2506.14253v8, Lemma 1.
The proof splits each host into as many Hall targets as its capacity and uses
a greedy independent subset to verify the capacitated Hall inequalities. -/

namespace Formal22.Total
open Graph

variable {n : Nat}

private def slots (φ : Fin n → Nat) : List (Fin n) :=
  (List.finRange n).flatMap (fun v => List.replicate (φ v) v)

noncomputable def mass (φ : Fin n → Nat) (S : Fin n → Prop) : Nat := by
  classical exact (List.ofFn (fun v => if S v then φ v else 0)).sum

theorem mass_eq_sum (φ : Fin n → Nat) (S : Fin n → Prop) :
    mass φ S = (by classical exact (List.ofFn (fun v => if S v then φ v else 0)).sum) := rfl

private theorem sum_add (f g : Fin n → Nat) :
    (List.ofFn (fun v => f v+g v)).sum = (List.ofFn f).sum+(List.ofFn g).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun v => f v.succ) (fun v => g v.succ)
    simp only [List.ofFn_succ,List.sum_cons]; omega

private theorem sum_mono (f g : Fin n → Nat) (h : ∀v,f v ≤ g v) :
    (List.ofFn f).sum ≤ (List.ofFn g).sum := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simpa only [List.ofFn_succ,List.sum_cons] using Nat.add_le_add (h 0)
      (ih (fun v => f v.succ) (fun v => g v.succ) (fun v => h v.succ))

private theorem sum_zero (n : Nat) : (List.ofFn (n := n) (fun _ => 0)).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ,ih]

theorem mass_mono (φ : Fin n → Nat) {S T : Fin n → Prop} (h : ∀ v,S v → T v) :
    mass φ S ≤ mass φ T := by
  classical
  unfold mass
  apply sum_mono
  intro v
  by_cases s : S v
  · simp [s,h v s]
  · simp [s]

theorem mass_union (φ : Fin n → Nat) (S T : Fin n → Prop) (dis : ∀v,S v → ¬T v) :
    mass φ (fun v => S v ∨ T v) = mass φ S + mass φ T := by
  classical
  unfold mass
  rw [← sum_add]
  congr 2
  funext v
  by_cases s : S v
  · simp [s,dis v s]
  · simp [s]

theorem mass_congr (φ : Fin n → Nat) {S T : Fin n → Prop} (eq : ∀ v, S v ↔ T v) :
    mass φ S = mass φ T := by
  exact Nat.le_antisymm (mass_mono φ (fun i => (eq i).mp)) (mass_mono φ (fun i => (eq i).mpr))

theorem mass_singleton (φ : Fin n → Nat) (v : Fin n) : mass φ (fun u => u=v) = φ v := by
  classical
  induction n with
  | zero => exact Fin.elim0 v
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [mass,List.ofFn_succ,Fin.succ_ne_zero,sum_zero]
    · simpa [mass,List.ofFn_succ,(Fin.succ_ne_zero i).symm] using ih (fun j=>φ j.succ) i

private theorem card_erase {m} (S : Fin m → Prop) (u : Fin m) (hu : S u) :
    Finite.card (fun v => S v ∧ v ≠ u) + 1 = Finite.card S := by
  have h := Finite.card_split S (fun v => v=u) (fun _ eq => eq ▸ hu)
  simpa [Finite.card_singleton] using h

/-- Transport cardinality along an injection on a predicate. The ambient ordinals
may have different sizes; a global map outside the predicate is unnecessary. -/
private theorem card_inj {a b : Nat} (P : Fin a → Prop) (Q : Fin b → Prop)
    (f : (x : Fin a) → P x → Fin b) (into : ∀ x h,Q (f x h))
    (inj : ∀ x y hx hy, f x hx = f y hy → x=y) : Finite.card P ≤ Finite.card Q := by
  classical
  by_cases hp : ∃x,P x
  · obtain ⟨x,px⟩ := hp
    let p := fun v => P v ∧ v ≠ x
    let q := fun v => Q v ∧ v ≠ f x px
    have into' (v) (hv : p v) : q (f v hv.1) :=
      ⟨into v hv.1,fun eq => hv.2 (inj v x _ _ eq)⟩
    have h := card_inj p q (fun v hv => f v hv.1) into'
      (fun u v hu hv eq => inj u v hu.1 hv.1 eq)
    have l := card_erase P x px
    have r := card_erase Q (f x px) (into x px)
    change Finite.card p + 1 = Finite.card P at l
    change Finite.card q + 1 = Finite.card Q at r
    omega
  · rw [Finite.card_empty (p := P) (fun x px => hp ⟨x,px⟩)]
    omega
termination_by Finite.card P
decreasing_by
  have l := card_erase P x px
  change Finite.card (fun v => P v ∧ v ≠ x) < Finite.card P
  omega

private theorem card_list (xs : List α) (S : α → Prop) :
    Finite.card (fun i : Fin xs.length => S (xs.get i)) =
       (by classical exact (xs.filter (fun v => decide (S v))).length) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if S x then 1 else 0) + Finite.card (fun i : Fin xs.length => S (xs.get i)) = _
    rw [ih]
    by_cases hx : S x <;> simp [hx,Nat.add_comm]

private theorem slot_count (φ : Fin n → Nat) (S : Fin n → Prop) :
    Finite.card (fun i : Fin (slots φ).length => S ((slots φ).get i)) = mass φ S := by
  classical
  rw [card_list]
  have calcLen (xs : List (Fin n)) :
      ((xs.flatMap (fun v => List.replicate (φ v) v)).filter (fun v => decide (S v))).length =
        (xs.map (fun v => if S v then φ v else 0)).sum := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      by_cases hs : S v <;> simp [List.filter_append,List.filter_replicate,hs,ih]
  have es : (List.finRange n).map (fun v => if S v then φ v else 0) =
      List.ofFn (fun v => if S v then φ v else 0) := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [List.finRange]
  simpa only [slots,mass,es] using calcLen (List.finRange n)

theorem capacityHall (P : Fin n → Prop) (A : Fin n → Fin n → Prop) (φ : Fin n → Nat)
    (h : ∀ T : Fin n → Prop, (∀ i,T i → P i) →
          Finite.card T ≤ mass φ (fun v => ∃ u,T u ∧ A u v)) :
    ∃ host : Fin n → Fin n, (∀ u, P u → A u (host u)) ∧
      ∀ v, Finite.card (fun u => P u ∧ host u=v) ≤ φ v := by
  classical
  let xs := slots φ
  let K := n+xs.length
  let src := fun (u : Fin n) => (⟨u.val,by dsimp [K]; have := u.isLt; omega⟩ : Fin K)
  let dst := fun (s : Fin xs.length) => (⟨s.val,by dsimp [K]; have := s.isLt; omega⟩ : Fin K)
  have srcInj {u v : Fin n} (e : src u=src v) : u=v := Fin.ext (congrArg (fun x : Fin K => x.val) e)
  have dstInj {i j : Fin xs.length} (e : dst i=dst j) : i=j := Fin.ext (congrArg (fun x : Fin K => x.val) e)
  let left := fun i => ∃ u,P u ∧ src u=i
  let R := fun i j => ∃ u s,src u=i ∧ dst s=j ∧ A u (xs.get s)
  have hall (Q : Fin K → Prop) (sub : ∀i,Q i → left i) :
      Finite.card Q ≤ Finite.card (fun j => ∃ i,Q i ∧ R i j) := by
    let T := fun u => Q (src u)
    have subT (u) (hu : T u) : P u := by
      obtain ⟨z,pz,eq⟩ := sub _ hu
      exact srcInj eq ▸ pz
    let back := fun i hi => Classical.choose (sub i hi)
    have back_src i (hi : Q i) : src (back i hi)=i := (Classical.choose_spec (sub i hi)).2
    have leftBound : Finite.card Q ≤ Finite.card T := by
      apply card_inj Q T back
      · intro i hi; change Q (src (back i hi)); simpa [back_src] using hi
      · intro i j hi hj e
        exact (back_src i hi).symm.trans ((congrArg src e).trans (back_src j hj))
    have mid := h T subT
    let right := fun v => ∃ u,T u ∧ A u v
    let usable := fun s : Fin xs.length => right (xs.get s)
    have C : Finite.card usable = mass φ right := slot_count φ right
    have D : Finite.card usable ≤ Finite.card (fun j => ∃ i,Q i ∧ R i j) := by
      apply card_inj _ _ (fun s _ => dst s)
      · rintro s ⟨u,hu,edge⟩
        exact ⟨src u,hu,u,s,rfl,rfl,edge⟩
      · exact fun _ _ _ _ eq => dstInj eq
    exact Nat.le_trans leftBound (Nat.le_trans mid (C ▸ D))
  obtain ⟨f,edges,injective⟩ := Finite.hall left R hall
  have choices u (hu : P u) : ∃ s : Fin xs.length, dst s=f (src u) ∧ A u (xs.get s) := by
    obtain ⟨v,s,vu,atSlot,e⟩ := edges _ ⟨u,hu,rfl⟩
    exact ⟨s,atSlot,srcInj vu ▸ e⟩
  let assign := fun u hu => Classical.choose (choices u hu)
  let host := fun u => if hu : P u then xs.get (assign u hu) else u
  refine ⟨host,?_,?_⟩
  · intro u hu
    simpa [host,hu,assign] using (Classical.choose_spec (choices u hu)).2
  · intro v
    let group := fun u => P u ∧ host u=v
    let pool := fun s : Fin xs.length => xs.get s=v
    have inPool u (hu : group u) : pool (assign u hu.1) := by
      have eq := hu.2
      simpa [host,hu.1,pool] using eq
    have D : Finite.card group ≤ Finite.card pool := by
      apply card_inj _ _ (fun u hu => assign u hu.1) inPool
      intro u z hu hz eq
      have x := (Classical.choose_spec (choices u hu.1)).1
      have y := (Classical.choose_spec (choices z hz.1)).1
      exact srcInj (injective _ _ ⟨u,hu.1,rfl⟩ ⟨z,hz.1,rfl⟩
        (x.symm.trans ((congrArg dst eq).trans y)))
    have C : Finite.card pool = mass φ (fun w => w=v) := slot_count φ (fun w => w=v)
    simpa only [C,mass_singleton] using D


private theorem smallest (T : Fin n → Prop) (order : Fin n → Nat) (v : Fin n) (tv : T v) :
    ∃ x, T x ∧ ∀ u,T u → order x ≤ order u := by
  classical
  by_cases lower : ∃ z,T z ∧ order z < order v
  · obtain ⟨z,tz,hz⟩ := lower
    exact smallest T order z tz
  · exact ⟨v,tv,fun u tu => by
      by_cases lt : order u < order v
      · exact (lower ⟨u,tu,lt⟩).elim
      · omega⟩
termination_by order v

/-- In any subset of clients, picking a smallest-ranked vertex and deleting its
closed neighborhood pays for every deleted vertex with that vertex's capacity. -/
theorem independentWitness (G : Simple n) (U : Fin n → Prop) (φ order : Fin n → Nat)
    (diff : ∀ u v,U u → U v → G.adj u v = true → order u ≠ order v)
    (bound : ∀ u,U u →
       Finite.card (fun v => U v ∧ order u < order v ∧ G.adj u v = true) + 1 ≤ φ u)
    (T : Fin n → Prop) (sub : ∀ u,T u → U u) :
    ∃ S : Fin n → Prop, (∀ u,S u → T u) ∧ Independent G S ∧ Finite.card T ≤ mass φ S := by
  classical
  by_cases any : ∃v,T v
  · obtain ⟨v,tv⟩ := any
    obtain ⟨x,tx,minX⟩ := smallest T order v tv
    let C := fun u => T u ∧ (u=x ∨ G.adj x u=true)
    let rest := fun u => T u ∧ ¬C u
    have xin : C x := ⟨tx,Or.inl rfl⟩
    let later := fun u => U u ∧ order x < order u ∧ G.adj x u=true
    have cBound : Finite.card C ≤ φ x := by
      have bySize : Finite.card C ≤ Finite.card (fun u => u=x ∨ later u) := by
        apply Finite.card_mono
        rintro u ⟨tu,e|edge⟩
        · exact Or.inl e
        · have le := minX u tu
          have ne := diff x u (sub x tx) (sub _ tu) edge
          exact Or.inr ⟨sub _ tu,by omega,edge⟩
      have dis (u) (eq : u=x) : ¬later u := by rintro ⟨_,lt,_⟩; subst u; omega
      rw [Finite.card_union (fun u => u=x) later dis,Finite.card_singleton] at bySize
      have b := bound x (sub x tx)
      change Finite.card later + 1 ≤ φ x at b
      omega
    have small : Finite.card rest < Finite.card T :=
      Finite.card_strict (fun _ hu => hu.1) ⟨x,tx,fun h => h.2 xin⟩
    obtain ⟨J,sj,indj,pay⟩ := independentWitness G U φ order diff bound rest (fun u hu => sub u hu.1)
    let add := fun u => J u ∨ u=x
    have inc (u) (hu : add u) : T u := hu.elim (fun ju => (sj _ ju).1) (fun eq => eq ▸ tx)
    have avoids (u) (ju : J u) : G.adj x u = false := by
      have rem := sj u ju
      cases e : G.adj x u with
      | false => rfl
      | true => exact (rem.2 ⟨rem.1,Or.inr e⟩).elim
    have ind : Independent G add := by
      rintro a b (ja|ea) (jb|eb)
      · exact indj a b ja jb
      · exact eb ▸ ((G.symm a x).trans (avoids a ja))
      · exact ea ▸ avoids b jb
      · rw [ea,eb,G.loopless]
    have apart (u) (ju : J u) : u ≠ x := fun eq => (sj u ju).2 (eq ▸ xin)
    have total := mass_union φ J (fun u => u=x) apart
    rw [mass_singleton] at total
    change mass φ (fun u => J u ∨ u=x) = mass φ J + φ x at total
    have cover := Finite.card_split T C (fun _ hu => hu.1)
    change Finite.card rest + Finite.card C = Finite.card T at cover
    exact ⟨add,inc,ind,by change Finite.card T ≤ mass φ (fun u => J u ∨ u=x); omega⟩
  · refine ⟨T,fun _ h => h,?_,?_⟩
    · exact fun u _ tu _ => (any ⟨u,tu⟩).elim
    · rw [Finite.card_empty (fun x tx => any ⟨x,tx⟩)]
      omega
termination_by Finite.card T
decreasing_by exact small

/-- DQ Lemma 1: every client can be assigned to one neighboring host, with
simultaneous capacity bounds. Equal ranks may be used by nonadjacent clients. -/
theorem wellStarCover (G : Simple n) (I U : Fin n → Prop) (φ order : Fin n → Nat)
    (indI : Independent G I) (dis : ∀ i, I i → ¬U i)
    (maxI : ∀ S : Fin n → Prop, (∀ i,S i → I i ∨ U i) → Independent G S → mass φ S ≤ mass φ I)
    (diff : ∀ u v,U u → U v → G.adj u v = true → order u ≠ order v)
    (bound : ∀ u,U u →
      Finite.card (fun v => U v ∧ order u < order v ∧ G.adj u v=true) + 1 ≤ φ u) :
    ∃ host : Fin n → Fin n, (∀ u,U u → I (host u) ∧ G.adj u (host u)=true) ∧
      ∀ v, Finite.card (fun u => U u ∧ host u=v) ≤ φ v := by
  classical
  apply capacityHall U (fun u v => I v ∧ G.adj u v = true) φ
  intro T sub
  obtain ⟨J,jt,indJ,pay⟩ := independentWitness G U φ order diff bound T sub
  let N := fun v => ∃ u,T u ∧ I v ∧ G.adj u v=true
  let keep := fun v => I v ∧ ¬N v
  have iN (v) (hv : N v) : I v := by obtain ⟨_,_,iv,_⟩ := hv; exact iv
  have ju (v) (jv : J v) : U v := sub _ (jt _ jv)
  have apart (v) (hv : keep v) : ¬J v := fun jv => dis v hv.1 (ju _ jv)
  have noEdge (v z) (kv : keep v) (jz : J z) : G.adj z v = false := by
    cases edge : G.adj z v with
    | false => rfl
    | true => exact (kv.2 ⟨z,jt _ jz,kv.1,edge⟩).elim
  have indNew : Independent G (fun v => keep v ∨ J v) := by
    rintro v z (kv|jv) (kz|jz)
    · exact indI v z kv.1 kz.1
    · exact (G.symm v z).trans (noEdge v z kv jz)
    · exact noEdge z v kz jv
    · exact indJ v z jv jz
  have upper := maxI _ (fun v h => h.elim (fun kv => Or.inl kv.1) (fun jv => Or.inr (ju _ jv))) indNew
  rw [mass_union φ keep J apart] at upper
  have decomp : mass φ keep + mass φ N = mass φ I := by
    rw [← mass_union φ keep N (fun _ k => k.2)]
    apply mass_congr
    intro v
    constructor
    · exact fun h => h.elim And.left (iN v)
    · intro iv
      by_cases inside : N v
      · exact Or.inr inside
      · exact Or.inl ⟨iv,inside⟩
  change Finite.card T ≤ mass φ N
  omega

end Formal22.Total
