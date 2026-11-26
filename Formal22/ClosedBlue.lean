import Formal22.BlueComponents
import Formal22.Chord

namespace Formal22.BlueComponents

def HasTwo {n} (B : Rel n) (v : Fin n) := ∃ a b, a ≠ b ∧ ∀ z, B v z ↔ z=a ∨ z=b

private theorem twoAt {n} {B : Rel n} {v a b : Fin n} (two : HasTwo B v)
    (ea : B v a) (eb : B v b) (ne : a ≠ b) : ∀ z, B v z ↔ z=a ∨ z=b := by
  obtain ⟨x,y,hxy,row⟩ := two
  obtain (hax|hay) := (row a).mp ea <;> obtain (hbx|hby) := (row b).mp eb
  · exact False.elim (ne (hax.trans hbx.symm))
  · simpa [hax,hby] using row
  · simpa [hay,hbx,or_comm] using row
  · exact False.elim (ne (hay.trans hby.symm))

private theorem otherAt {n} {B : Rel n} {v a : Fin n} (two : HasTwo B v) (e : B v a) :
    ∃ b, b ≠ a ∧ B v b ∧ ∀ z, B v z ↔ z=a ∨ z=b := by
  obtain ⟨x,y,hxy,row⟩ := two
  rcases (row a).mp e with hx|hy
  · exact ⟨y,hx ▸ Ne.symm hxy,(row y).mpr (Or.inr rfl),hx ▸ row⟩
  · exact ⟨x,hy ▸ hxy,(row x).mpr (Or.inl rfl),by simpa [hy,or_comm] using row⟩

/-- Boolean indicator of a vertex set, used to express its cardinality parity. -/
noncomputable def shoreMask {n} (s : Fin n → Prop) : Fin n → Bool := by
  classical exact fun i => decide (s i)

/-- Structural consequences of the odd multicactus characterization. A closed
bad component is either a lone edge, or has an odd host shore, connectivity
after deleting one vertex, and a four-vertex path of consecutive degree two. -/
def BadComponentShape {n} (B : Rel n) (A : Fin n → Prop) (root : Fin n) : Prop :=
 (∃ a b, Reach B root a ∧ B a b ∧ ∀ z, Reach B root z → z=a ∨ z=b) ∨
 (Parity.sumBits (shoreMask (fun a => Reach B root a ∧ A a)) = true ∧
  (∀ v x y, Reach B root x → Reach B root y → x ≠ v → y ≠ v →
    Reach (fun i j => (Reach B root i ∧ B i j) ∧ i ≠ v ∧ j ≠ v) x y) ∧
  ∃ l m k r, Reach B root m ∧ B l m ∧ B m k ∧ B k r ∧ l ≠ k ∧ m ≠ r ∧
     HasTwo B l ∧ HasTwo B m ∧ HasTwo B k ∧ HasTwo B r)

private structure Corner {n} (B F : Rel n) (A : Fin n → Prop) (root : Fin n) where
  h : Fin n
  w : Fin n
  v : Fin n
  t : Fin n
  inH : Reach B root h
  host : A h
  clientW : ¬A w
  clientV : ¬A v
  active : F h t
  eW : B h w
  eV : B h v
  twoW : HasTwo B w
  distinct : w ≠ v
  row : ∀ z, B h z ↔ z=w ∨ z=v

private theorem pickCorner {n} {B F : Rel n} {A : Fin n → Prop} {root : Fin n}
    (sym : ∀ x y, B x y → B y x)
    (cross : ∀ x y, B x y → (A x ↔ ¬A y))
    (active : ∀ u, ¬A u → ∃ h t, B u h ∧ F h t)
    (four : ∃ l m k r, Reach B root m ∧ B l m ∧ B m k ∧ B k r ∧ l ≠ k ∧ m ≠ r ∧
        HasTwo B l ∧ HasTwo B m ∧ HasTwo B k ∧ HasTwo B r) : Nonempty (Corner B F A root) := by
  classical
  obtain ⟨l,m,k,r,pm,lm,mk,kr,lk,mr,dl,dm,dk,dr⟩ := four
  have select {u a b} (p : Reach B root u) (nau : ¬A u) (dua : B u a) (dub : B u b)
      (ab : a ≠ b) (du : HasTwo B u) (da : HasTwo B a) (db : HasTwo B b) :
      Nonempty (Corner B F A root) := by
    obtain ⟨h,t,uh,ht⟩ := active u nau
    have dh := ((twoAt du dua dub ab h).mp uh).elim (fun e => e ▸ da) (fun e => e ▸ db)
    obtain ⟨v,vu,hv,row⟩ := otherAt dh (sym _ _ uh)
    have ah := (cross h u (sym _ _ uh)).mpr nau
    exact ⟨⟨h,u,v,t,.step p uh,ah,nau,(cross _ _ hv).mp ah,ht,sym _ _ uh,hv,du,Ne.symm vu,row⟩⟩
  by_cases am : A m
  · exact select (.step pm mk) ((cross m k mk).mp am) (sym _ _ mk) kr mr dk dm dr
  · exact select pm am (sym _ _ lm) mk lk dm dl dk

private theorem noClosedSingle {n} {B F : Rel n} {A : Fin n → Prop} {root : Fin n}
    (cross : ∀ x y, B x y → (A x ↔ ¬A y))
    (within : ∀ x y, F x y → A x ∧ A y) (loopF : ∀ x, ¬F x x)
    (active : ∀ u, ¬A u → ∃ h t, B u h ∧ F h t) (closed : Closed F B root)
    (one : ∃ a b, Reach B root a ∧ B a b ∧ ∀ z, Reach B root z → z=a ∨ z=b) : False := by
  classical
  obtain ⟨a,b,pa,ab,only⟩ := one
  have aux {u x} (p : Reach B root u) (cu : ¬A u)
      (two : ∀ z, Reach B root z → z=u ∨ z=x) : False := by
    obtain ⟨h,t,uh,ht⟩ := active u cu
    have ph := Reach.step p uh
    have pt := closed _ _ ph ht
    have sides := within _ _ ht
    have hx : h = x := (two _ ph).resolve_left (fun e => cu (e ▸ sides.1))
    have tx : t = x := (two _ pt).resolve_left (fun e => cu (e ▸ sides.2))
    exact loopF h (tx.trans hx.symm ▸ ht)
  by_cases aa : A a
  · exact aux (.step pa ab) ((cross _ _ ab).mp aa) (fun z p => (only z p).symm)
  · exact aux pa aa only

private def siteSum {n} (f : Fin n → Nat) : Nat := (List.ofFn f).sum

private theorem plusSum {n} (f g : Fin n → Nat) :
    siteSum (fun i => f i + g i) = siteSum f + siteSum g := by
  induction n with
  | zero => simp [siteSum]
  | succ n ih =>
    have a := ih (fun i => f i.succ) (fun i => g i.succ)
    simp only [siteSum, List.ofFn_succ, List.sum_cons] at a ⊢
    omega

private def point {n} (u : Fin n) (j : Fin n) := if j = u then 1 else 0

private theorem zeroSum (n : Nat) : siteSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => simp [siteSum]
  | succ n ih => simpa [siteSum,List.ofFn_succ] using ih

private theorem pointSum {n} (u : Fin n) : siteSum (point u) = 1 := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) u
    · simpa [siteSum,point,List.ofFn_succ,Fin.succ_ne_zero] using zeroSum n
    · simpa [siteSum,point,List.ofFn_succ,(Fin.succ_ne_zero i).symm] using ih i

private theorem degTwo {n} (G : Graph.Simple n) {v : Fin n} (hh : HasTwo (fun x y => G.adj x y = true) v) :
    Parity.degree G v = 2 := by
  obtain ⟨a,b,ab,row⟩ := hh
  have fn : (fun j => if G.adj v j then 1 else 0) = (fun j => point a j + point b j) := by
    funext j
    by_cases e : j = a <;> by_cases f : j = b <;> simp [row, point, e,f,ab,Ne.symm ab] <;> omega
  change siteSum _ = _
  rw [fn,plusSum,pointSum,pointSum]

private theorem degThree {n} (G : Graph.Simple n) {v a b c : Fin n} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (row : ∀ j, G.adj v j = true ↔ j=a ∨ j=b ∨ j=c) : Parity.degree G v = 3 := by
  have fn : (fun j => if G.adj v j then 1 else 0) =
      (fun j => (point a j + point b j) + point c j) := by
    funext j
    by_cases ea : j=a <;> by_cases eb : j=b <;> by_cases ec : j=c <;>
      simp [row,point,ea,eb,ec,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc] <;> omega
  change siteSum _ = _
  rw [fn,plusSum,plusSum,pointSum,pointSum,pointSum]

private theorem doubled {n} (G : Graph.Simple n) (mask : Parity.Bits n)
    {v : Fin n} (dark : ∀ z, mask v z = false) :
    Parity.weightedDegree G mask v = 2 * Parity.degree G v := by
  let f := fun z => if G.adj v z then 1 else 0
  have e : (fun z => if G.adj v z then (if mask v z then 1 else 2) else 0) =
      (fun z => f z + f z) := by
    funext z
    cases h : G.adj v z <;> simp [f,h,dark]
  change siteSum _ = 2*siteSum f
  rw [e,plusSum]; omega

private theorem singleHeavy {n} (G : Graph.Simple n) (mask : Parity.Bits n)
    {v h : Fin n} (adj : G.adj v h = true)
    (row : ∀ z, mask v z = true ↔ G.adj v z = true ∧ z ≠ h) :
    Parity.weightedDegree G mask v = Parity.degree G v + 1 := by
  let f := fun z => if G.adj v z then 1 else 0
  have e : (fun z => if G.adj v z then (if mask v z then 1 else 2) else 0) =
      (fun z => f z + point h z) := by
    funext z
    by_cases zh : z = h
    · subst z; simp [f,point,adj,row]
    · cases he : G.adj v z <;> simp [f,point,he,zh,row]
  change siteSum _ = siteSum f + 1
  rw [e,plusSum,pointSum]

private noncomputable def toGraph {n} (R : Rel n) (sym : ∀ x y, R x y → R y x)
    (loop : ∀ x, ¬R x x) : Graph.Simple n := by
  classical
  exact ⟨fun x y => decide (R x y), fun x y => by
    by_cases h : R x y
    · simp [h,sym x y h]
    · have no : ¬R y x := fun e => h (sym y x e)
      simp [h,no], fun x => by simp [loop x]⟩

private theorem graph_adj {n} {R : Rel n} (sym : ∀ x y, R x y → R y x)
    (loop : ∀ x, ¬R x x) (x y) : (toGraph R sym loop).adj x y = true ↔ R x y := by
  classical simp [toGraph]

private theorem avoidLeaf {n} {B : Rel n} {v h w x y : Fin n}
    (row : ∀ j, B h j ↔ j=w ∨ j=v) (sym : ∀ u z, B u z → B z u)
    (xh : x ≠ h) (yh : y ≠ h)
    (p : Reach (fun i j => B i j ∧ i ≠ v ∧ j ≠ v) x y) :
    Parity.Walk (fun i j => B i j ∧ i ≠ h ∧ j ≠ h ∧ i ≠ v ∧ j ≠ v) x y := by
  classical
  let proj := fun i => if i = h then w else i
  have aux {z} (path : Reach (fun i j => B i j ∧ i ≠ v ∧ j ≠ v) x z) :
      Parity.Walk (fun i j => B i j ∧ i ≠ h ∧ j ≠ h ∧ i ≠ v ∧ j ≠ v) x (proj z) := by
    induction path with
    | refl => simpa [proj,xh] using (Parity.Walk.nil x)
    | @step i j _ e ih =>
      rcases e with ⟨e,iv,jv⟩
      by_cases ihh : i = h
      · subst i
        have jw := ((row j).mp e).resolve_right jv
        simpa [proj,jw] using ih
      · by_cases jhh : j = h
        · subst j
          have iw := ((row i).mp (sym _ _ e)).resolve_right iv
          simpa [proj,iw] using ih
        · have tail : Parity.Walk (fun i j => B i j ∧ i ≠ h ∧ j ≠ h ∧ i ≠ v ∧ j ≠ v) x i := by simpa [proj,ihh] using ih
          simpa [proj,jhh] using Parity.Walk.snoc tail ⟨e,ihh,jhh,iv,jv⟩
  simpa [proj,yh] using aux p

private theorem repairCorner {n} {B F : Rel n} {A : Fin n → Prop} {root}
    (sym : ∀ x y, B x y → B y x) (loop : ∀ x, ¬ B x x)
    (cross : ∀ x y, B x y → (A x ↔ ¬A y))
    (within : ∀ x y, F x y → A x ∧ A y) (fsym : ∀ x y, F x y → F y x)
    (loopF : ∀ x, ¬ F x x) (closed : Closed F B root)
    (odd : Parity.sumBits (shoreMask (fun x => Reach B root x ∧ A x)) = true)
    (conn : ∀ v x y, Reach B root x → Reach B root y → x ≠ v → y ≠ v →
      Reach (fun i j => (Reach B root i ∧ B i j) ∧ i ≠ v ∧ j ≠ v) x y)
    (p : Corner B F A root) : Nonempty (ComponentPlan B F root) := by
  classical
  obtain ⟨h,w,v,t,inh,ah,cw,cv,fht,hw,hv,dw,wv,hrow⟩ := p
  let C := Reach B root
  change C h at inh
  let K : Rel n := fun x y => C x ∧ B x y
  have ks : ∀ x y, K x y → K y x := fun _ _ ⟨hx,e⟩ => ⟨.step hx e,sym _ _ e⟩
  let E := Add K h t
  have sy : ∀ x y, E x y → E y x := by
    rintro x y (k|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl (ks _ _ k)
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  have ht : h ≠ t := fun e => loopF h (e ▸ fht)
  have el : ∀ x, ¬E x x := by
    rintro x (k|⟨e₁,e₂⟩|⟨e₁,e₂⟩)
    · exact loop x k.2
    · exact ht (e₁.symm.trans e₂)
    · exact ht (e₂.symm.trans e₁)
  let G := toGraph E sy el
  have adj : ∀ x y, G.adj x y = true ↔ E x y := graph_adj sy el
  have int_ : C t := closed _ _ inh fht
  have inw : C w := .step inh hw
  have inv : C v := .step inh hv
  have at_ := (within _ _ fht).2
  have wh : w ≠ h := fun e => cw (e ▸ ah)
  have vh : v ≠ h := fun e => cv (e ▸ ah)
  have wt : w ≠ t := fun e => cw (e ▸ at_)
  have vt : v ≠ t := fun e => cv (e ▸ at_)
  have loci {x y} (e : E x y) : C x ∧ C y := by
    rcases e with k|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨k.1,.step k.1 k.2⟩
    · exact ⟨inh,int_⟩
    · exact ⟨int_,inh⟩
  have hE (j) : G.adj h j = true ↔ j=w ∨ j=v ∨ j=t := by
    rw [adj]
    simp [E,Add,K,Pair,inh,hrow,ht,or_assoc]
  have dh := degThree G wv wt vt hE
  have dwG : Parity.degree G w = 2 := by
    apply degTwo
    obtain ⟨i,j,ij,da⟩ := dw
    exact ⟨i,j,ij,fun z => by change G.adj w z = true ↔ _; rw [adj]; simp [E,Add,K,Pair,inw,wh,wt,da]⟩
  let side := shoreMask (fun x => C x ∧ A x)
  let free : Rel n := fun x y => K x y ∧ x ≠ h ∧ y ≠ h ∧ x ≠ v ∧ y ≠ v
  have rs : ∀ x y, free x y → free y x := fun _ _ ⟨e,xh,yh,xv,yv⟩ =>
    ⟨ks _ _ e,yh,xh,yv,xv⟩
  have edgeFree : ∀ x y, free x y → G.adj x y = true :=
    fun x y e => (adj x y).mpr (Or.inl e.1)
  let mask : Parity.Bits n := fun x y =>
    decide (x ≠ h ∧ y ≠ h ∧ Parity.degree G v = 3 ∧ E x y ∧ (x=v ∨ y=v))
  have ms : Parity.Symmetric mask := by
    intro x y
    have equiv : E x y ↔ E y x := ⟨sy _ _,sy _ _⟩
    simp only [mask,decide_eq_decide]
    constructor <;> rintro ⟨ha,hb,deg,e,one⟩
    · exact ⟨hb,ha,deg,equiv.mp e,one.symm⟩
    · exact ⟨hb,ha,deg,equiv.mpr e,one.symm⟩
  have off : ∀ x y, G.adj x y = false → mask x y = false := by
    intro x y no
    have ne : ¬ E x y := fun e => by have e1 := (adj x y).mpr e; simp [no] at e1
    simp [mask,ne]
  have high : Parity.weightedDegree G mask h = 6 := by
    rw [doubled G mask (fun z => by simp [mask]), dh]
  have valV : Parity.weightedDegree G mask v % 2 = 0 ∧ Parity.weightedDegree G mask v ≠ 6 := by
    by_cases deg : Parity.degree G v = 3
    · have vv := singleHeavy G mask ((adj v h).mpr (Or.inl ⟨inv,sym _ _ hv⟩))
        (fun z => by simp [mask,deg,vh,adj,and_comm])
      omega
    · have vv := doubled G mask (v := v) (fun z => by simp [mask,deg])
      omega
  have sh : side h = true := by simp [side,shoreMask,inh,ah]
  have sv : side v = false := by simp [side,shoreMask,cv]
  have frozenH : Parity.Frozen free h := fun _ e => e.2.1 rfl
  have frozenV : Parity.Frozen free v := fun _ e => e.2.2.2.1 rfl
  have needs {x : Fin n} (mem : x ∈ Parity.disagreements mask (Parity.flipped side h)) :
      C x ∧ x ≠ h ∧ x ≠ v := by
    have mismatch : Parity.sumBits (mask x) ≠ Parity.flipped side h x := by
      exact bne_iff_ne.mp (List.mem_filter.mp mem).2
    have par := Parity.weightedDegree_parity G mask off x
    have xh : x ≠ h := by
      rintro rfl
      simp [high] at par
      exact mismatch (by simp [Parity.flipped,sh,← par])
    have xv : x ≠ v := by
      rintro rfl
      simp [valV.1] at par
      exact mismatch (by simp [Parity.flipped,vh,sv,← par])
    refine ⟨?_,xh,xv⟩
    apply Classical.byContradiction
    intro out
    have zero (y) : G.adj x y = false := by
      cases e : G.adj x y
      · rfl
      · exact False.elim (out (loci ((adj _ _).mp e)).1)
    have deg0 : Parity.weightedDegree G mask x = 0 := by
      simpa only [Parity.weightedDegree,zero,Bool.false_eq_true,↓reduceIte,siteSum] using zeroSum n
    simp [deg0] at par
    exact mismatch (by simp [Parity.flipped,xh,side,shoreMask,out,← par])
  have walk : ∀ x ∈ Parity.disagreements mask (Parity.flipped side h),
      ∀ y ∈ Parity.disagreements mask (Parity.flipped side h), Parity.Walk free x y := by
    intro x mx y my
    obtain ⟨cx,xh,xv⟩ := needs mx
    obtain ⟨cy,yh,yv⟩ := needs my
    have krow (z) : K h z ↔ z=w ∨ z=v := by simp [K,inh,hrow]
    exact avoidLeaf krow ks xh yh (conn v x y cx cy xv yv)
  have scross : ∀ x y, G.adj x y = true → x ≠ h → y ≠ h → side x ≠ side y := by
    intro x y he xh yh
    have be : B x y := by
      rcases (adj _ _).mp he with k|⟨ex,_⟩|⟨_,ey⟩
      · exact k.2
      · exact False.elim (xh ex)
      · exact False.elim (yh ey)
    obtain ⟨cx,cy⟩ := loci ((adj _ _).mp he)
    by_cases a : A y
    · have na : ¬A x := fun ax => (cross _ _ be).mp ax a
      simp [side,shoreMask,cx,cy,a,na]
    · have ax := (cross _ _ be).mpr a
      simp [side,shoreMask,cx,cy,a,ax]
  have guard : ∀ y, G.adj h y = true → side h ≠ side y →
      Parity.degree G y ≤ 2 ∨ (Parity.Frozen free y ∧ Parity.weightedDegree G mask h ≠ Parity.weightedDegree G mask y) := by
    intro y e opp
    rcases (hE y).mp e with rfl|rfl|rfl
    · exact Or.inl (Nat.le_of_eq dwG)
    · exact Or.inr ⟨frozenV,by omega⟩
    · exact False.elim (opp (by simp [sh,side,shoreMask,int_,at_,inh,ah]))
  obtain ⟨weights,symm,_,proper⟩ := Parity.repair_one_chord G side h free rs edgeFree mask
    ms off odd scross walk frozenH (by omega) guard
  let ew := fun x y => if weights x y then Graph.Weight.one else .two
  have transfer (x) : localSum E ew x = Parity.weightedDegree G weights x := by
    unfold localSum Parity.weightedDegree
    congr 2; funext y
    by_cases e : E x y <;> cases hw : weights x y <;> simp [ew,hw,adj,e,Graph.Weight.val]
  refine ⟨⟨E,ew,sy,el,fun x y => by simp [ew,symm x y],fun _ _ _ e => (loci e).2,
     fun _ _ pp e => Or.inl ⟨pp,e⟩,?_,?_⟩⟩
  · rintro x y _ (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl e.2
    · exact Or.inr fht
    · exact Or.inr (fsym _ _ fht)
  · intro x y _ edge
    rw [transfer,transfer]
    exact proper _ _ ((adj _ _).mpr edge)

/-- The only external classification input. Its hypotheses mention one connected
component that has no proper weighting. Its conclusions describe
that component's vertices, parities, connectivity, and degrees. -/
def BadBipartiteStructure (n : Nat) : Prop :=
  ∀ (B : Rel n) (A : Fin n → Prop), (∀ u v, B u v → B v u) → (∀ u, ¬B u u) →
    (∀ u v, B u v → (A u ↔ ¬A v)) → ∀ root, ¬ GoodAt B root → BadComponentShape B A root

/-- A bridge and a second edge prohibit both exceptional shapes: the component
has at least three vertices, and a separating edge is incompatible with vertex
deletion connectivity. Thus no separate bridge-classification assumption is used. -/
theorem bridge_of_classification {n} (twz : BadBipartiteStructure n) : BridgeCriterion n := by
  classical
  intro D sym loop bi a b ab cut second
  apply Classical.byContradiction
  intro bad
  obtain ⟨s,hs⟩ := bi
  let A := fun z => s z = true
  have cross (x y) (e : D x y) : A x ↔ ¬ A y := by
    have h := hs _ _ e
    change s x = true ↔ ¬s y = true
    cases ex : s x <;> cases ey : s y <;> simp_all
  have pb := Reach.edge ab
  have aneb : a ≠ b := fun e => loop a (e ▸ ab)
  obtain ⟨i,j,pi,ij,diff⟩ := second
  have third : ∃ z, Reach D a z ∧ z ≠ a ∧ z ≠ b := by
    by_cases ia : i = a
    · subst i
      exact ⟨j,.step pi ij,fun ja => loop a (ja ▸ ij),
        fun jb => diff (Or.inl ⟨rfl,jb⟩)⟩
    · by_cases ib : i = b
      · subst i
        exact ⟨j,.step pi ij,fun ja => diff (Or.inr ⟨rfl,ja⟩),fun jb => loop b (jb ▸ ij)⟩
      · exact ⟨i,pi,ia,ib⟩
  obtain ⟨z,pz,za,zb⟩ := third
  rcases twz D A sym loop cross a bad with single | ⟨_,after,_⟩
  · obtain ⟨l,r,_,_,only⟩ := single
    rcases only a (.refl _) with h₁|h₁ <;> rcases only b pb with h₂|h₂ <;>
      rcases only z pz with h₃|h₃ <;> simp_all
  · apply cut
    have first := after b a z (.refl a) pz aneb zb
    have last := after a z b pz pb za (Ne.symm aneb)
    have lift₁ : Reach (fun u v => D u v ∧ ¬Pair a b u v) a z := by
      apply first.mono
      rintro u v ⟨⟨_,e⟩,un,vn⟩
      refine ⟨e,?_⟩
      rintro (⟨_,vb⟩|⟨ub,_⟩)
      · exact vn vb
      · exact un ub
    have lift₂ : Reach (fun u v => D u v ∧ ¬Pair a b u v) z b := by
      apply last.mono
      rintro u v ⟨⟨_,e⟩,un,vn⟩
      refine ⟨e,?_⟩
      rintro (⟨ua,_⟩|⟨_,va⟩)
      · exact un ua
      · exact vn va
    exact lift₁.trans lift₂

/-- Blue repair lemma for arbitrary finite B,F, conditional solely on the
structural content of the published bad-bipartite-graph classification. -/
theorem blueRepair {n} (B F : Rel n) (A : Fin n → Prop)
    (sym : ∀ x y, B x y → B y x) (loop : ∀ x, ¬ B x x)
    (cross : ∀ x y, B x y → (A x ↔ ¬ A y))
    (within : ∀ x y, F x y → A x ∧ A y) (fsym : ∀ x y, F x y → F y x)
    (loopF : ∀ x, ¬F x x)
    (active : ∀ u, ¬A u → ∃ h t, B u h ∧ F h t)
    (twz : BadBipartiteStructure n) :
    ∃ (E : Rel n) (w : Fin n → Fin n → Graph.Weight),
      (∀ u v, E u v → E v u) ∧ (∀ u, ¬E u u) ∧ (∀ u v, w u v = w v u) ∧
      (∀ u v, B u v → E u v) ∧ (∀ u v, E u v → B u v ∨ F u v) ∧
      ∀ u v, E u v → localSum E w u ≠ localSum E w v := by
  classical
  have bi : Bipartite B := by
    refine ⟨shoreMask A,?_⟩
    intro u v e
    by_cases av : A v
    · have au : ¬ A u := fun h => (cross _ _ e).mp h av
      simp [shoreMask,av,au]
    · have au := (cross _ _ e).mpr av
      simp [shoreMask,av,au]
  apply blueRepair_of_closed B F sym loop bi fsym (bridge_of_classification twz)
  intro root closed bad
  rcases twz B A sym loop cross root bad with one|⟨odd,conn,four⟩
  · exact False.elim (noClosedSingle cross within loopF active closed one)
  · obtain ⟨c⟩ := pickCorner sym cross active four
    exact repairCorner sym loop cross within fsym loopF closed odd conn c


/-- If the host shore in a connected component had even cardinality, opposite
sum parities on its two shores would already give a proper edge weighting. -/
theorem oddShoreOfBad {n} {B : Rel n} {A : Fin n → Prop} {root : Fin n}
    (sym : ∀ x y, B x y → B y x) (loop : ∀ x, ¬ B x x)
    (cross : ∀ x y, B x y → (A x ↔ ¬ A y))
    (bad : ¬ GoodAt B root) :
    Parity.sumBits (shoreMask (fun x => Reach B root x ∧ A x)) = true := by
  classical
  let side := shoreMask (fun x => Reach B root x ∧ A x)
  change Parity.sumBits side = true
  cases e : Parity.sumBits side with
  | true => rfl
  | false =>
    apply False.elim
    apply bad
    let G := toGraph B sym loop
    let w : Parity.Bits n := fun _ _ => false
    have ws : Parity.Symmetric w := fun _ _ => rfl
    have off : ∀ i j, G.adj i j = false → w i j = false := fun _ _ _ => rfl
    have bitZero (k : Nat) : Parity.sumBits (fun _ : Fin k => false) = false := by
      induction k with
      | zero => rfl
      | succ k ih => simpa [Parity.sumBits,List.ofFn_succ,Bool.false_xor] using ih
    have needs {x} (h : x ∈ Parity.disagreements w side) : Reach B root x := by
      have ne := bne_iff_ne.mp (List.mem_filter.mp h).2
      by_cases rx : Reach B root x
      · exact rx
      · exact False.elim (ne (by simp [w,bitZero,side,shoreMask,rx]))
    have walks {x y} (p : Reach B x y) : Parity.Walk B x y := by
      induction p with
      | refl => exact .nil _
      | step _ ed ih => exact .snoc ih ed
    have cp : ∀ x ∈ Parity.disagreements w side,
        ∀ y ∈ Parity.disagreements w side, Parity.Walk B x y :=
      fun _ mx _ my => walks (((needs mx).flip sym).trans (needs my))
    obtain ⟨u,sy,_,target⟩ := Parity.realise_weighted_targets G B sym
      (fun i j h => (graph_adj sym loop i j).mpr h) w ws off side cp
      (Parity.disagreements_even w ws (fun _ => rfl) side e)
    let ew := fun i j => if u i j then Graph.Weight.one else .two
    have transfer (x) : localSum B ew x = Parity.weightedDegree G u x := by
      unfold localSum Parity.weightedDegree
      congr 2; funext y
      by_cases ed : B x y <;> cases hu : u x y <;>
        simp [ew,hu,G,graph_adj,ed,Graph.Weight.val]
    refine ⟨ew,fun i j => by simp [ew,sy i j],?_⟩
    intro i j ri edge eq
    have rj := Reach.step ri edge
    rw [transfer,transfer] at eq
    have diff : side i ≠ side j := by
      by_cases aj : A j
      · have ai : ¬ A i := fun h => (cross _ _ edge).mp h aj
        simp [side,shoreMask,ri,rj,ai,aj]
      · have ai := (cross _ _ edge).mpr aj
        simp [side,shoreMask,ri,rj,ai,aj]
    exact diff ((target i).symm.trans ((congrArg (fun s : Nat => decide (s%2=1)) eq).trans (target j)))

end Formal22.BlueComponents
