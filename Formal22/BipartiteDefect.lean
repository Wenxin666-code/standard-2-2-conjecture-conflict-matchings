import Formal22.OddCactus
import Formal22.TotalCover

/-! Light matching defects in a bipartite graph, relative to the
Thomassen–Wu–Zhang classification of the components without a proper weighting. -/

namespace Formal22.BipartiteDefect
open Graph BlueComponents

variable {n : Nat}

abbrev Weights (n : Nat) := Fin n → Fin n → Weight

def BadEdge (D : Rel n) (w : Weights n) (x y : Fin n) : Prop :=
  D x y ∧ localSum D w x = localSum D w y

private theorem pw {a b i j : Fin n} : Pair a b i j ↔ Pair a b j i := by
  unfold Pair; simp only [and_comm (a := i=a),and_comm (a := i=b),or_comm]

private theorem twoSum (D : Rel n) (w : Weights n) {x p q : Fin n} (pq : p ≠ q)
    (row : ∀ y,D x y ↔ y=p ∨ y=q) : localSum D w x = (w x p).val+(w x q).val := by
  classical
  have split := Total.mass_union (fun y => (w x y).val) (fun y => y=p) (fun y => y=q)
    (fun _ i j => pq (i.symm.trans j))
  rw [Total.mass_singleton,Total.mass_singleton] at split
  exact (Total.mass_congr _ row).trans split

private theorem sideToggle (f : Fin n → Bool) (j : Fin n) :
    Parity.sumBits (fun i => if i=j then !f i else f i) = !Parity.sumBits f := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Parity.sumBits,List.ofFn_succ,Fin.succ_ne_zero,Bool.not_xor]
    · have tail := ih (fun i => f i.succ) k
      simp only [Parity.sumBits,List.ofFn_succ,List.foldr_cons,(Fin.succ_ne_zero k).symm,
        ↓reduceIte,Fin.succ_inj] at tail ⊢
      rw [tail,Bool.xor_not]

private theorem zeroBits (n : Nat) : Parity.sumBits (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Parity.sumBits,List.ofFn_succ,Bool.false_xor] using ih

private theorem extend {D : Rel n} {r : Fin n} (ds : ∀ x y,D x y → D y x)
    (dl : ∀x,¬D x x) (frozen : Fin n → Prop) (w : Weights n) (sw : ∀x y,w x y=w y x)
    (target : Fin n → Bool) (even : Parity.sumBits target=false)
    (out : ∀ x,¬Reach D r x → target x=false)
    (agree : ∀ x,frozen x → decide (localSum D w x % 2 = 1) = target x)
    (conn : ∀ x y,Reach D r x → Reach D r y → ¬frozen x → ¬frozen y →
      Reach (fun i j => D i j ∧ ¬frozen i ∧ ¬frozen j) x y) :
    ∃ t : Weights n, (∀x y,t x y=t y x) ∧
      (∀x y,Reach D r x → D x y → frozen x → t x y=w x y) ∧
      (∀x,Reach D r x → decide (localSum D t x % 2=1) = target x) := by
  classical
  let G : Simple n := ⟨fun x y => decide (D x y),fun x y => by
      simp [show D x y ↔ D y x from ⟨ds x y,ds y x⟩],fun x => by simp [dl x]⟩
  let mask : Parity.Bits n := fun x y => decide (Reach D r x ∧ D x y ∧ w x y=.one)
  have sy : Parity.Symmetric mask := by
    intro x y; simp only [mask,decide_eq_decide]
    constructor
    · rintro ⟨rx,e,hw⟩; exact ⟨.step rx e,ds _ _ e,(sw _ _).trans hw⟩
    · rintro ⟨ry,e,hw⟩; exact ⟨.step ry e,ds _ _ e,(sw _ _).trans hw⟩
  have off (x y) (h : G.adj x y=false) : mask x y=false := by
    have ne : ¬D x y := by simpa [G] using h
    simp [mask,ne]
  let wt : Parity.Bits n → Weights n := fun t x y => if t x y then .one else .two
  have sums (t : Parity.Bits n) (x) : localSum D (wt t) x = Parity.weightedDegree G t x := by
    unfold localSum Parity.weightedDegree; congr 2; funext y
    by_cases e : D x y <;> cases hv : t x y <;> simp [G,wt,e,hv,Weight.val]
  have maskRow (x y) (rx : Reach D r x) (e : D x y) : wt mask x y = w x y := by
    cases hw : w x y <;> simp [wt,mask,rx,e,hw]
  have old (x) (rx : Reach D r x) : localSum D (wt mask) x = localSum D w x := by
    unfold localSum; congr 2; funext y
    by_cases he : D x y <;> simp [he,maskRow x y rx]
  have live {x} (hx : x ∈ Parity.disagreements mask target) : Reach D r x ∧ ¬ frozen x := by
    have ne := bne_iff_ne.mp (List.mem_filter.mp hx).2
    by_cases rx : Reach D r x
    · refine ⟨rx,fun fx => ne ?_⟩
      rw [← Parity.weightedDegree_parity G mask off,← sums,old x rx,agree x fx]
    · exact False.elim (ne (by simpa [mask,rx,zeroBits] using (out x rx).symm))
  let free := fun x y => D x y ∧ ¬frozen x ∧ ¬frozen y
  have syF x y (e : free x y) : free y x := ⟨ds _ _ e.1,e.2.2,e.2.1⟩
  have toWalk {i j} (p : Reach free i j) : Parity.Walk free i j := by
    induction p with | refl => exact .nil _ | step _ e ih => exact .snoc ih e
  obtain ⟨t,st,keep,hit⟩ := Parity.realise_weighted_targets G free syF
    (fun x y e => by simpa [G] using e.1)
    mask sy off target (fun x hx y hy => toWalk (conn x y (live hx).1 (live hy).1 (live hx).2 (live hy).2))
    (Parity.disagreements_even mask sy (fun x => off x x (G.loopless x)) target even)
  refine ⟨wt t,fun x y => by simp [wt,st x y],?_,fun x _ => by rw [sums]; exact hit x⟩
  intro x y rx e fx
  have fixed := keep x y (fun h => h.2.1 fx)
  simpa only [wt,fixed] using maskRow x y rx e

private theorem trim {D : Rel n} (ds : ∀ x y,D x y → D y x) (p q : Fin n) (_pq : p ≠ q)
    (leaf : ∀ z, D p z → z=q) {x y} (hx : x ≠ p) (hy : y ≠ p) (walk : Reach D x y) :
    Reach (fun i j => D i j ∧ i≠p ∧ j≠p) x y := by
  let proj := fun i => if i=p then q else i
  have go {v} (w : Reach D x v) : Reach (fun i j => D i j ∧ i≠p ∧ j≠p) x (proj v) := by
    induction w with
    | refl => simpa [proj,hx] using (Reach.refl x)
    | @step i j _ e ih =>
      by_cases h : i=p
      · subst i
        have hj := leaf j e; simpa [proj,hj,Ne.symm _pq] using ih
      by_cases k : j=p
      · subst j
        have hi := leaf i (ds i p e)
        simpa [proj,hi,Ne.symm _pq] using ih
      · exact by simpa [proj,h,k] using Reach.step ih (show D (proj i) j ∧ proj i ≠ p ∧ j≠p
           from by simpa [proj,h] using (show D i j ∧ i≠p ∧ j≠p from ⟨e,h,k⟩))
  simpa [proj,hy] using go walk

private structure Chain (D : Rel n) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  e : Fin n
  distinct : [a,b,c,d,e].Nodup
  atB : ∀ z,D b z ↔ z=a ∨ z=c
  atC : ∀ z,D c z ↔ z=b ∨ z=d
  atD : ∀ z,D d z ↔ z=c ∨ z=e
  twoE : HasTwo D e
  twoNeighborsA : ∃ y,y ≠ b ∧ D a y

private theorem oldEdges {S : OddCactus.Sites n} {D K : Rel n} (h : OddCactus.Built n S D K) :
    (∀ x y,D x y → S x) ∧ (∀ x y,K x y → D x y) := by
  induction h with
  | start a b ne =>
    exact ⟨fun _ _ he => he.elim (fun p => Or.inl p.1) (fun p => Or.inr p.1),fun _ _ he => he⟩
  | attach old e l r mark fr ih =>
    refine ⟨?_,?_⟩
    · rintro x y (oldxy|⟨j,hj,⟨ex,_⟩|⟨ex,_⟩⟩)
      · exact Or.inl (ih.1 _ _ oldxy)
      · exact Or.inr ⟨j,by omega,ex.symm⟩
      · exact Or.inr ⟨j+1,by omega,ex.symm⟩
    · rintro x y (oldxy|⟨j,hj,_,ep⟩)
      · exact Or.inl (ih.2 _ _ oldxy)
      · exact Or.inr ⟨j,hj,ep⟩

private theorem edgeOrChain {S : OddCactus.Sites n} {D K : Rel n} (h : OddCactus.Built n S D K) :
    (∃ a b, S a ∧ D a b ∧ ∀z,S z → z=a ∨ z=b) ∨ ∃ p : Chain D,S p.b := by
  cases h with
  | start a b ne => exact .inl ⟨a,b,.inl rfl,.inl ⟨rfl,rfl⟩,fun _ h => h⟩
  | @attach S D K old ear l r mark fresh =>
    have L : 5 ≤ ear.len := by have := ear.positive; unfold OddCactus.Ear.len; omega
    have neq (i j : Nat) (hi : i≤ear.len) (hj : j≤ear.len) (ne : i≠j) : ear.atIndex i ≠ ear.atIndex j :=
      fun eq => ne (ear.injective i j hi hj eq)
    have row (i : Nat) (pos : 0<i) (cap : i<ear.len) (z) :
        (D (ear.atIndex i) z ∨ ear.edge (ear.atIndex i) z) ↔
        z=ear.atIndex (i-1) ∨ z=ear.atIndex (i+1) := by
      constructor
      · rintro (de|⟨j,hj,⟨eq,atZ⟩|⟨eq,atZ⟩⟩)
        · exact (fresh i pos cap ((oldEdges old).1 _ _ de)).elim
        · have h := ear.injective i j (by change i≤ear.len; omega) (by change j≤ear.len; omega) eq
          subst j; exact Or.inr atZ
        · have h := ear.injective i (j+1) (by change i≤ear.len; omega) (by change j+1≤ear.len; omega) eq
          exact Or.inl (atZ.trans (congrArg ear.atIndex (by omega)))
      · rintro (rfl|rfl)
        · exact Or.inr ⟨i-1,by omega,Or.inr ⟨congrArg ear.atIndex (by omega),rfl⟩⟩
        · exact Or.inr ⟨i,cap,Or.inl ⟨rfl,rfl⟩⟩
    have allDiff {i j : Nat} (hi : i≤4) (hj : j≤4) (ne : i≠j) := neq i j (by omega) (by omega) ne
    have nd : [ear.atIndex 0,ear.atIndex 1,ear.atIndex 2,ear.atIndex 3,ear.atIndex 4].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
        not_false_eq_true]
      repeat' constructor
      all_goals apply allDiff <;> decide
    let p : Chain (fun x y => D x y ∨ ear.edge x y) := ⟨_,_,_,_,_,nd,row 1 (by decide) (by omega),
      row 2 (by decide) (by omega),row 3 (by decide) (by omega),
      ⟨_,_,neq 3 5 (by omega) (by omega) (by decide),row 4 (by decide) (by omega)⟩,
      ⟨_,neq ear.len 1 (by omega) (by omega) (by omega),Or.inl ((oldEdges old).2 _ _ mark)⟩⟩
    exact Or.inr ⟨p,Or.inr ⟨1,by omega,rfl⟩⟩

private theorem orientation {D : Rel n} {A : Fin n → Prop} {r : Fin n}
    (ds : ∀ x y,D x y → D y x) (dl : ∀ x,¬D x x) (cut : ∀ x y,D x y → (A x ↔ ¬A y))
    (bad : ¬GoodAt D r) (o : Fin n) (hr : Reach D r o) :
    ∃ s : Fin n → Bool, s o=true ∧ Parity.sumBits s=true ∧ (∀x,¬Reach D r x → s x=false) ∧
      (∀ x y,Reach D r x → D x y → s x ≠ s y) := by
  classical
  let Q := fun x => A x ↔ A o
  have alt x y (e : D x y) : Q x ↔ ¬ Q y := by
    have c := cut x y e
    by_cases ao : A o <;> simp [Q,ao,c]
  let s := shoreMask (fun x => Reach D r x ∧ Q x)
  refine ⟨s,by simp [s,shoreMask,Q,hr],oddShoreOfBad ds dl alt bad,
    fun x h => by simp [s,shoreMask,h],?_⟩
  intro x y rx e
  have ry := Reach.step rx e
  have flip := alt _ _ e
  by_cases q : Q y <;> simp [s,shoreMask,rx,ry,flip,q]

private theorem thirdBound {D : Rel n} (w : Weights n) {x i j : Fin n} (ij : i≠j)
    (ei : D x i) (ej : D x j) (more : ¬HasTwo D x) : 3 ≤ localSum D w x := by
  classical
  have extra : ∃ k,D x k ∧ k≠i ∧ k≠j := by
    apply Classical.byContradiction
    intro no; apply more
    refine ⟨i,j,ij,fun k => ⟨fun e => ?_,fun o => o.elim (fun h => h ▸ ei) (fun h => h ▸ ej)⟩⟩
    by_cases h : k=i
    · exact .inl h
    · exact .inr (Classical.byContradiction (fun f => no ⟨k,e,h,f⟩))
  obtain ⟨k,ek,ki,kj⟩ := extra
  let f := fun z => (w x z).val
  have le : Total.mass f (fun z => (z=i ∨ z=j) ∨ z=k) ≤ localSum D w x :=
    Total.mass_mono f (fun z h => by rcases h with (rfl|rfl)|rfl <;> assumption)
  rw [Total.mass_union f _ _ (by rintro z (rfl|rfl) h; exact ki h.symm; exact kj h.symm),
    Total.mass_union f _ _ (fun _ a b => ij (a.symm.trans b)),Total.mass_singleton,
    Total.mass_singleton,Total.mass_singleton] at le
  have pos (z) : 1 ≤ f z := by cases h : w x z <;> simp [f,h,Weight.val]
  have := pos i; have := pos j; have := pos k; omega

private def DoubleGood (D : Rel n) (r : Fin n) :=
  ∃ w : Weights n, (∀ i j,w i j=w j i) ∧ ∀ i j,Reach D r i → BadEdge D w i j →
    w i j=.one ∧ HasTwo D i ∧ HasTwo D j ∧ ∀ k,BadEdge D w i k → k=j

private abbrev StableAt (D : Rel n) (r : Fin n) :=
  ∀ v x y,Reach D r x → Reach D r y → x≠v → y≠v →
    Reach (fun i j => D i j ∧ i≠v ∧ j≠v) x y

private theorem handleHigh {D : Rel n} {A : Fin n → Prop} {r : Fin n}
    (ds : ∀ x y,D x y → D y x) (dl : ∀ x,¬D x x) (cut : ∀ x y,D x y → (A x ↔ ¬A y))
    (bad : ¬GoodAt D r) (stable : StableAt D r) (p : Chain D) (rb : Reach D r p.b)
    (notTwo : ¬HasTwo D p.a) : DoubleGood D r := by
  classical
  obtain ⟨a,b,c,d,e,nd,atB,atC,atD,twoE,extra⟩ := p
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true,not_false_eq_true] at nd
  obtain ⟨⟨ab,ac,ad,ae⟩,⟨bc,bd,be⟩,⟨cd,ce⟩,de⟩ := nd
  dsimp only at notTwo rb
  have ba := (atB a).mpr (.inl rfl)
  have cb := (atC b).mpr (.inl rfl)
  have twoB : HasTwo D b := ⟨a,c,ac,atB⟩
  have twoC : HasTwo D c := ⟨b,d,bd,atC⟩
  obtain ⟨s,sb,odd,out,opp⟩ := orientation ds dl cut bad b rb
  let target := fun x => if x=b then !s x else s x
  let w : Weights n := fun _ _ => .one
  have score : localSum D w b=2 := by rw [twoSum D w ac atB]; rfl
  obtain ⟨t,ts,keep,hit⟩ := extend ds dl (fun x => x=b) w (fun _ _ => rfl)
    target (Parity.flip_target_even s b odd)
    (fun x hx => by have ne : x≠b := fun h => hx (h ▸ rb); simp [target,ne,out x hx])
    (fun x eq => by subst x; simp [score,target,sb])
    (stable b)
  have fixed (j) (ej : D b j) : t b j=.one := keep b j rb ej rfl
  have valB : localSum D t b=2 := by
    rw [twoSum D t ac atB,fixed a ba,fixed c (ds _ _ cb)]; rfl
  obtain ⟨j,jb,aj⟩ := extra
  have valA := thirdBound t jb aj (ds _ _ ba) notTwo
  have only (i j) (ri : Reach D r i) (h : BadEdge D t i j) : Pair b c i j := by
    have ⟨ed,eq⟩ := h
    by_cases ib : i=b
    · subst i
      rcases (atB _).mp ed with rfl|rfl
      · omega
      · exact .inl ⟨rfl,rfl⟩
    by_cases jb : j=b
    · subst j
      rcases (atB _).mp (ds _ _ ed) with rfl|rfl
      · omega
      · exact .inr ⟨rfl,rfl⟩
    have ev := (hit i ri).symm.trans ((congrArg (fun z : Nat => decide (z%2=1)) eq).trans (hit j (.step ri ed)))
    exact (opp i j ri ed (by simpa [target,ib,jb] using ev)).elim
  refine ⟨t,ts,?_⟩
  intro i j ri h
  have row := only i j ri h
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨fixed _ (ds _ _ cb),twoB,twoC,fun k hk => by simpa [Pair,bc] using only _ k ri hk⟩
  · exact ⟨(ts _ _).trans (fixed _ (ds _ _ cb)),twoC,twoB,
      fun k hk => by simpa [Pair,Ne.symm bc] using only _ k ri hk⟩

private theorem handleLow {D : Rel n} {A : Fin n → Prop} {r : Fin n}
    (ds : ∀ x y,D x y → D y x) (dl : ∀ x,¬D x x) (cut : ∀ x y,D x y → (A x ↔ ¬A y))
    (bad : ¬GoodAt D r) (stable : StableAt D r) (p : Chain D) (rb : Reach D r p.b)
    (twoA : HasTwo D p.a) : DoubleGood D r := by
  classical
  obtain ⟨a,b,c,d,e,nd,atB,atC,atD,twoE,extra⟩ := p
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true,not_false_eq_true] at nd
  obtain ⟨⟨ab,ac,ad,ae⟩,⟨bc,bd,be⟩,⟨cd,ce⟩,de⟩ := nd
  dsimp only at twoA rb
  have ba := (atB a).mpr (.inl rfl)
  have bcE := (atB c).mpr (.inr rfl)
  have cdE := (atC d).mpr (.inr rfl)
  have deE := (atD e).mpr (.inr rfl)
  have ra := rb.step ba
  have rc := rb.step bcE
  have rd := rc.step cdE
  obtain ⟨s,sa,odd,out,opp⟩ := orientation ds dl cut bad a ra
  have sb : s b=false := by cases z : s b <;> first | rfl | exact (opp b a rb ba (z.trans sa.symm)).elim
  have sc : s c=true := by cases z : s c <;> first | rfl | exact (opp b c rb bcE (sb.trans z.symm)).elim
  have sd : s d=false := by cases z : s d <;> first | rfl | exact (opp c d rc cdE (sc.trans z.symm)).elim
  let s1 := fun x => if x=b then !s x else s x
  let s2 := fun x => if x=c then !s1 x else s1 x
  let target := fun x => if x=d then !s2 x else s2 x
  have even : Parity.sumBits target=false := by
    change Parity.sumBits (fun x => if x=d then !s2 x else s2 x)=false
    rw [sideToggle,show Parity.sumBits s2 = !Parity.sumBits s1 from sideToggle s1 c,
      show Parity.sumBits s1 = !Parity.sumBits s from sideToggle s b,odd]
    rfl
  let F := fun x => x=b ∨ x=c ∨ x=d
  let w : Weights n := fun x y => if Pair a b x y ∨ Pair d e x y then .one else .two
  have sw x y : w x y=w y x := by simp only [w,pw (i := x) (j := y)]
  have wba : w b a = .one := by simp [w,Pair]
  have wbc : w b c = .two := by simp [w,Pair,Ne.symm ab,Ne.symm ac,bd,be]
  have wcd : w c d = .two := by simp [w,Pair,Ne.symm ac,Ne.symm bc,cd,ce]
  have wde : w d e = .one := by simp [w,Pair]
  have vals (t : Weights n) (ts : ∀ x y,t x y=t y x)
      (hba : t b a=.one) (hbc : t b c=.two) (hcd : t c d=.two) (hde : t d e=.one) :
      localSum D t b=3 ∧ localSum D t c=4 ∧ localSum D t d=3 := by
    rw [twoSum D t ac atB,twoSum D t bd atC,twoSum D t ce atD,ts c b,ts d c,hba,hbc,hcd,hde]
    decide
  have va := vals w sw wba wbc wcd wde
  have agree (x) (fx : F x) : decide (localSum D w x%2=1) = target x := by
    rcases fx with h|h|h <;> subst x <;> simp [target,s1,s2,va.1,va.2.1,va.2.2,bc,bd,cd,
      Ne.symm bc,Ne.symm bd,Ne.symm cd,sb,sc,sd]
  have ext_ (x) (h : ¬F x) : target x=s x := by
    have ⟨hb,hc,hd⟩ : x≠b ∧ x≠c ∧ x≠d := by simpa [F,not_or] using h
    simp [target,s1,s2,hb,hc,hd]
  have targetOut (x) (hx : ¬Reach D r x) : target x=false := by
    apply (ext_ x _).trans (out _ hx)
    rintro (h|h|h) <;> subst x <;> contradiction
  let N := fun x y => D x y ∧ x≠c ∧ y≠c
  let M := fun x y => N x y ∧ x≠b ∧ y≠b
  have ns (x y) (h : N x y) : N y x := ⟨ds _ _ h.1,h.2.2,h.2.1⟩
  have ms (x y) (h : M x y) : M y x := ⟨ns _ _ h.1,h.2.2,h.2.1⟩
  have conn x y (rx : Reach D r x) (ry : Reach D r y) (xf : ¬F x) (yf : ¬F y) :
      Reach (fun i j => D i j ∧ ¬F i ∧ ¬F j) x y := by
    have ⟨xb,xc,xd⟩ : x≠b ∧ x≠c ∧ x≠d := by simpa [F,not_or] using xf
    have ⟨yb,yc,yd⟩ : y≠b ∧ y≠c ∧ y≠d := by simpa [F,not_or] using yf
    have path : Reach N x y := stable c x y rx ry xc yc
    have step : Reach M x y := trim ns b a (Ne.symm ab)
      (fun z h => ((atB z).mp h.1).resolve_right h.2.2) xb yb path
    have done := trim ms d e de (fun z h => ((atD z).mp h.1.1).resolve_left h.1.2.2) xd yd step
    apply done.mono
    intro i j h
    exact ⟨h.1.1.1,by simpa [F,not_or] using And.intro h.1.2.1 (And.intro h.1.1.2.1 h.2.1),
      by simpa [F,not_or] using And.intro h.1.2.2 (And.intro h.1.1.2.2 h.2.2)⟩
  obtain ⟨t,ts,keep,hit⟩ := extend ds dl F w sw target even targetOut agree conn
  have tba := (keep b a rb ba (Or.inl rfl)).trans wba
  have tbc := (keep b c rb bcE (Or.inl rfl)).trans wbc
  have tcd := (keep c d rc cdE (Or.inr (.inl rfl))).trans wcd
  have tde := (keep d e rd deE (Or.inr (.inr rfl))).trans wde
  obtain ⟨vb,vc,vd⟩ := vals t ts tba tbc tcd tde
  let Q := fun i j => Pair a b i j ∨ Pair d e i j
  have atF (i j) (fi : F i) (edge : BadEdge D t i j) : Q i j := by
    rcases edge with ⟨h,eq⟩
    rcases fi with h'|h'|h' <;> subst i
    · rcases (atB _).mp h with h|h <;> subst j
      · exact .inl (.inr ⟨rfl,rfl⟩)
      · omega
    · rcases (atC _).mp h with h|h <;> subst j <;> omega
    · rcases (atD _).mp h with h|h <;> subst j
      · omega
      · exact .inr (.inl ⟨rfl,rfl⟩)
  have only i j (ri : Reach D r i) (h : BadEdge D t i j) : Q i j := by
    by_cases fi : F i
    · exact atF _ _ fi h
    by_cases fj : F j
    · simpa only [Q,pw (i := i) (j := j)] using atF j i fj ⟨ds _ _ h.1,h.2.symm⟩
    have parity := (hit i ri).symm.trans ((congrArg (fun z : Nat => decide (z%2=1)) h.2).trans (hit j (.step ri h.1)))
    exact (opp _ _ ri h.1 (by rwa [ext_ _ fi,ext_ _ fj] at parity)).elim
  have twoB : HasTwo D b := ⟨a,c,ac,atB⟩
  have twoD : HasTwo D d := ⟨c,e,ce,atD⟩
  refine ⟨t,ts,?_⟩
  intro i j ri h
  have det (k) (q : Q i k) : ∀ j,Q i j → k=j := by
    intro j qj
    rcases q with (⟨h1,h2⟩|⟨h1,h2⟩)|(⟨h1,h2⟩|⟨h1,h2⟩) <;>
      rcases qj with (⟨h3,h4⟩|⟨h3,h4⟩)|(⟨h3,h4⟩|⟨h3,h4⟩) <;> omega
  have onlyOne := fun k hk => det k (only i k ri hk) j (only i j ri h)
  have q := only i j ri h
  rcases q with (⟨h1,h2⟩|⟨h1,h2⟩)|(⟨h1,h2⟩|⟨h1,h2⟩) <;> subst i <;> subst j
  · exact ⟨(ts _ _).trans tba,twoA,twoB,onlyOne⟩
  · exact ⟨tba,twoB,twoA,onlyOne⟩
  · exact ⟨tde,twoD,twoE,onlyOne⟩
  · exact ⟨(ts _ _).trans tde,twoE,twoD,onlyOne⟩

/-- Both ends have only the indicated neighbor. -/
def IsolatedEdge (D : Rel n) (x y : Fin n) :=
  (∀ z,D x z → z=y) ∧ (∀ z,D y z → z=x)

/-- Every edge of the component can be bypassed after its own deletion. -/
def BridgelessAt (D : Rel n) (r : Fin n) :=
  ∀ x y,Reach D r x → D x y → Reach (fun i j => D i j ∧ ¬Pair x y i j) x y

private def Permitted (D : Rel n) (x y : Fin n) :=
  IsolatedEdge D x y ∨ (HasTwo D x ∧ HasTwo D y ∧ BridgelessAt D x)

private def SolvedAt (D : Rel n) (r : Fin n) :=
  ∃ w : Weights n, (∀ x y,w x y=w y x) ∧ ∀ x y, Reach D r x → BadEdge D w x y →
    w x y=.one ∧ Permitted D x y ∧ ∀ z,BadEdge D w x z → z=y

private theorem single {D : Rel n} {a b r : Fin n} (ds : ∀ x y,D x y → D y x)
    (dl : ∀ x,¬ D x x) (only : ∀z,Reach D r z → z=a ∨ z=b) : SolvedAt D r := by
  refine ⟨fun _ _ => .one,fun _ _ => rfl,?_⟩
  have uniq i j k (ri : Reach D r i) (ij : D i j) (ik : D i k) : k=j := by
    have ijne : i≠j := fun eq => dl _ (eq ▸ ij)
    have ikne : i≠k := fun eq => dl _ (eq ▸ ik)
    rcases only i ri with ia|ib <;> rcases only j (.step ri ij) with ja|jb <;>
      rcases only k (.step ri ik) with ka|kb <;> omega
  intro x y rx h
  exact ⟨rfl,Or.inl ⟨fun z hz => uniq _ _ _ rx h.1 hz,
    fun z hz => uniq _ _ _ (.step rx h.1) (ds _ _ h.1) hz⟩,fun z hz => uniq _ _ _ rx h.1 hz.1⟩

private theorem bypass {D : Rel n} {r x : Fin n} (ds : ∀ i j,D i j → D j i)
    (dl : ∀ i,¬ D i i) (bi : Bipartite D) (bridge : BridgeCriterion n)
    (bad : ¬GoodAt D r) (rx : Reach D r x) (deg : HasTwo D x) : BridgelessAt D x := by
  intro s t xs st
  apply Classical.byContradiction
  intro cut
  obtain ⟨i,j,ij,row⟩ := deg
  have xi := (row i).mpr (.inl rfl)
  have xj := (row j).mpr (.inr rfl)
  have sne : s≠t := fun eq => dl _ (eq ▸ st)
  have diff : ¬Pair s t x i ∨ ¬Pair s t x j := by
    by_cases h : Pair s t x i
    · right; intro h'
      rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases h' with ⟨h3,h4⟩|⟨h3,h4⟩ <;> omega
    · exact .inl h
  have extra : ∃ k l,Reach D s k ∧ D k l ∧ ¬Pair s t k l := by
    rcases diff with di|dj
    · exact ⟨x,i,xs.flip ds,xi,di⟩
    · exact ⟨x,j,xs.flip ds,xj,dj⟩
  obtain ⟨w,sw,good⟩ := bridge D ds dl bi s t st cut extra
  exact bad ⟨w,sw,fun i j ri e => good i j (((rx.trans xs).flip ds).trans ri) e⟩

private theorem widen {D : Rel n} {r : Fin n}
    (q : Chain (fun x y => Reach D r x ∧ D x y)) (rb : Reach D r q.b) :
    ∃ p : Chain D,Reach D r p.b := by
  obtain ⟨a,b,c,d,e,nd,atB,atC,atD,twoE,extra⟩ := q
  dsimp only at rb
  have ra := rb.step ((atB _).mpr (.inl rfl)).2
  have rc := rb.step ((atB _).mpr (.inr rfl)).2
  have rd := rc.step ((atC _).mpr (.inr rfl)).2
  have re := rd.step ((atD _).mpr (.inr rfl)).2
  obtain ⟨i,j,ij,row⟩ := twoE
  obtain ⟨k,kb,ak⟩ := extra
  let p : Chain D := ⟨a,b,c,d,e,nd,fun z => by simpa [rb] using atB z,
    fun z => by simpa [rc] using atC z,fun z => by simpa [rd] using atD z,
    ⟨i,j,ij,fun z => by simpa [re] using row z⟩,⟨k,kb,ak.2⟩⟩
  exact ⟨p,rb⟩

private theorem each (twz : OddCactus.Classification n) (D : Rel n)
    (ds : ∀ i j,D i j → D j i) (dl : ∀ i,¬ D i i) (bi : Bipartite D) (r : Fin n) :
    SolvedAt D r := by
  classical
  by_cases good : GoodAt D r
  · obtain ⟨w,sw,h⟩ := good
    exact ⟨w,sw,fun i j ri bad => (h _ _ ri bad.1 bad.2).elim⟩
  obtain ⟨s,hs⟩ := bi
  let A := fun x => s x = true
  have cross x y (ed : D x y) : A x ↔ ¬A y := by
    have h := hs _ _ ed
    cases ex : s x <;> cases ey : s y <;> simp [A,ex,ey] at h ⊢
  obtain ⟨marks,built⟩ := twz D A ds dl cross r good
  rcases (OddCactus.structure_of_classification twz) D A ds dl cross r good with
    ⟨_,_,_,_,only⟩|⟨_,conn,_⟩
  · exact single ds dl only
  rcases edgeOrChain built with ⟨_,_,_,_,only⟩|⟨q,rq⟩
  · exact single ds dl only
  obtain ⟨p,rp⟩ := widen q rq
  have stable : StableAt D r := fun v x y rx ry xv yv =>
    (conn v x y rx ry xv yv).mono fun _ _ h => ⟨h.1.2,h.2⟩
  have dg : DoubleGood D r := by
    by_cases h : HasTwo D p.a
    · exact handleLow ds dl cross good stable p rp h
    · exact handleHigh ds dl cross good stable p rp h
  obtain ⟨w,sw,ok⟩ := dg
  refine ⟨w,sw,?_⟩
  intro x y rx h
  obtain ⟨weight,dx,dy,row⟩ := ok x y rx h
  exact ⟨weight,Or.inr ⟨dx,dy,bypass ds dl ⟨s,hs⟩
    (bridge_of_classification (OddCactus.structure_of_classification twz)) good rx dx⟩,row⟩

/-- In every finite bipartite simple graph, there is one symmetric weighting
whose equal-sum edges form a matching of weight-one edges. Each such edge
is an isolated edge, or both its ends have degree two in a bridgeless component.
The sole literature premise is the explicit TWZ odd-multicactus classification. -/
theorem lightMatching (twz : OddCactus.Classification n) (D : Rel n)
    (ds : ∀ i j,D i j → D j i) (dl : ∀ i,¬ D i i) (bi : Bipartite D) :
    ∃ w : Weights n, (∀ x y,w x y=w y x) ∧ Graph.IsMatching (BadEdge D w) ∧
      ∀ x y,BadEdge D w x y → w x y=.one ∧
        (IsolatedEdge D x y ∨ (HasTwo D x ∧ HasTwo D y ∧ BridgelessAt D x)) := by
  classical
  let rep := fun (v : Fin n) => Classical.choose (show ∃u,Reach D v u from ⟨v,.refl _⟩)
  have here v : Reach D (rep v) v := (Classical.choose_spec (show ∃u,Reach D v u from ⟨v,.refl _⟩)).flip ds
  have same {i j} (e : D i j) : rep i=rep j := by
    have eq : Reach D i=Reach D j := funext fun z => propext
      ⟨fun ri => (Reach.edge (ds _ _ e)).trans ri,fun rj => (Reach.edge e).trans rj⟩
    unfold rep; congr 1
  let w := fun x => Classical.choose (each twz D ds dl bi x)
  have spec x := Classical.choose_spec (each twz D ds dl bi x)
  let t := fun i j => if D i j then w (rep i) i j else .one
  have sy i j : t i j=t j i := by
    by_cases e : D i j
    · simp only [t,if_pos e,if_pos (ds _ _ e),same e]
      exact (spec _).1 _ _
    · have rev : ¬D j i := fun f => e (ds _ _ f)
      simp [t,e,rev]
  have score i : localSum D t i = localSum D (w (rep i)) i := by
    unfold localSum; congr 2; funext j
    by_cases e : D i j <;> simp [t,e]
  have loc {i j} (h : BadEdge D t i j) : BadEdge D (w (rep i)) i j := by
    refine ⟨h.1,?_⟩
    have he := h.2
    rwa [score i,score j,← same h.1] at he
  refine ⟨t,sy,?_,?_⟩
  · intro i j k h q
    exact (((spec _).2 i k (here i) (loc q)).2.2 j (loc h))
  · intro i j h
    obtain ⟨light,okay,_⟩ := (spec _).2 i j (here i) (loc h)
    exact ⟨by simpa [t,h.1] using light,okay⟩

end Formal22.BipartiteDefect
