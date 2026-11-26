import Formal22.Assembly
import Formal22.RecolourClosure

namespace Formal22.GlobalRecolour
open Graph
variable {n : Nat} {G : Simple n}
abbrev V (n : Nat) := Fin n
abbrev Bad (L : Labelling G) := Conflict L .red

def touched (L : Labelling G) (u : V n) : Prop := ∃ v, Bad L u v

def frozen (L K : Labelling G) : Prop :=
  ∀ u v, G.adj u v = true → ¬ Bad L u v → K.label u v = L.label u v

def proper (K : Labelling G) : Prop := ∀ c u v, ¬ Conflict K c u v

def light (L : Labelling G) : Prop := ∀ u v, Bad L u v → (L.label u v).2 = .one

private theorem adj_rev {u v : V n} (e : G.adj u v = true) : G.adj v u = true :=
  (G.symm v u).trans e

private theorem edge_rev (L : Labelling G) {c} {u v : V n} (e : HasColour L c u v) :
    HasColour L c v u := ⟨adj_rev e.1,(congrArg Prod.fst (L.symm v u)).trans e.2⟩

private theorem bad_rev (L : Labelling G) {u v : V n} (e : Bad L u v) :
    Bad L v u := ⟨edge_rev L e.1,e.2.symm⟩

noncomputable def mate (L : Labelling G) (u : V n) : V n := by
  classical exact if h : touched L u then h.choose else u

private def lower (u v : V n) := if u.val ≤ v.val then u else v

private theorem lower_symm (u v : V n) : lower u v = lower v u := by
  by_cases h : u.val = v.val
  · have eq : u = v := Fin.ext h; simp [eq]
  · by_cases d : u.val ≤ v.val
    · have r : ¬v.val ≤ u.val := by omega
      simp [lower,d,r]
    · have r : v.val ≤ u.val := by omega
      simp [lower,d,r]

noncomputable def edgeId (L : Labelling G) (u : V n) : V n := lower u (mate L u)

private theorem mate_spec (L : Labelling G) {u} (h : touched L u) : Bad L u (mate L u) := by
  classical simpa [mate,h] using h.choose_spec

private theorem id_spec (L : Labelling G) (matching : IsMatching (Bad L))
    {u v} (e : Bad L u v) : edgeId L u = lower u v := by
  have t : touched L u := ⟨v,e⟩
  rw [edgeId,matching u _ _ (mate_spec L t) e]

private theorem id_pair (L : Labelling G) (matching : IsMatching (Bad L))
    {u v} (e : Bad L u v) : edgeId L u = edgeId L v := by
  rw [id_spec L matching e,id_spec L matching (bad_rev L e),lower_symm]

private def amt (K : Labelling G) (c : Colour) (u v : V n) : Nat := by
  exact if G.adj u v && decide ((K.label u v).1 = c) then (K.label u v).2.val else 0

private theorem amt_on (K : Labelling G) {c} {u v : V n} (e : HasColour K c u v) :
    amt K c u v = (K.label u v).2.val := by simp [amt,e.1,e.2]

private theorem amt_off (K : Labelling G) {c} {u v : V n} (e : ¬ HasColour K c u v) :
    amt K c u v = 0 := by
  by_cases g : G.adj u v = true
  · have h : (K.label u v).1 ≠ c := fun h => e ⟨g,h⟩
    simp [amt,g,h]
  · simp [amt,g]

private theorem amt_sym (K : Labelling G) (c : Colour) (u v : V n) :
    amt K c u v = amt K c v u := by simp only [amt,G.symm u v,K.symm u v]

private theorem amt_same {L K : Labelling G} (fix : frozen L K) {u v} (h : ¬Bad L u v) (c : Colour) :
    amt L c u v = amt K c u v := by
  by_cases g : G.adj u v = true
  · simp [amt,fix u v g h]
  · simp [amt,g]

private theorem sum_exchange (f g : V n → Nat) (i : V n) (fix : ∀ j, j ≠ i → f j = g j) :
    (List.ofFn f).sum + g i = (List.ofFn g).sum + f i := by
  let point := fun (w : Nat) (j : V n) => if i=j then w else 0
  have eq : (fun j => f j + point (g i) j) = (fun j => g j + point (f i) j) := by
    funext j
    by_cases h : j=i
    · subst j; simp [point,Nat.add_comm]
    · simp [point,Ne.symm h,fix j h]
  have m := congrArg (fun k : V n → Nat => (List.ofFn k).sum) eq
  simp only [Assembly.ofFn_add,point,Assembly.pointSum] at m
  exact m

private theorem exchange (L K : Labelling G) (matching : IsMatching (Bad L)) (fix : frozen L K)
    {u v} (e : Bad L u v) (c : Colour) :
    colourSum L c u + amt K c u v = colourSum K c u + amt L c u v := by
  exact sum_exchange (amt L c u) (amt K c u) v
    (fun j d => amt_same fix (fun h => d (matching u _ _ h e)) _)

private theorem untouched_sum (L K : Labelling G) (fix : frozen L K) {u} (no : ¬touched L u) (c : Colour) :
    colourSum L c u = colourSum K c u := by
  change (List.ofFn (amt L c u)).sum = (List.ofFn (amt K c u)).sum
  congr 2
  exact funext (fun j => amt_same fix (fun h => no ⟨j,h⟩) _)

private theorem must_flip (L K : Labelling G) (matching : IsMatching (Bad L))
    (fix : frozen L K) (okay : proper K) {u v} (e : Bad L u v) : (K.label u v).1 = .blue := by
  by_cases b : (K.label u v).1 = .red
  · have a := exchange L K matching fix e .red
    have c := exchange L K matching fix (bad_rev L e) .red
    rw [amt_sym K .red v u,amt_sym L .red v u,← e.2] at c
    exact (okay _ _ _ ⟨⟨e.1.1,b⟩,by omega⟩).elim
  · cases h : (K.label u v).1 <;> simp_all

noncomputable def indicator (L : Labelling G) (v : V n) : Nat := by
  classical exact if touched L v then 1 else 0

noncomputable def revisedRed (L : Labelling G) (v : V n) := colourSum L .red v - indicator L v

def residualRed (L : Labelling G) : Prop := ∀ u v, HasColour L .red u v → ¬Bad L u v →
  revisedRed L u ≠ revisedRed L v

def separated (L : Labelling G) : Prop := ∀ u v, Bad L u v → colourSum L .blue u ≠ colourSum L .blue v

/-- In a blue-proper labelling the moved-edge endpoint test is precisely the
weak (2,2) requirement of Baudon, Bensmail and Vayssieres on all edges. -/
theorem separated_iff_weak (L : Labelling G) (blue : BlueProper L) :
    separated L ↔ ∀ u v, G.adj u v = true →
      colourSum L .red u ≠ colourSum L .red v ∨ colourSum L .blue u ≠ colourSum L .blue v := by
  constructor
  · intro sep u v edge
    by_cases rr : colourSum L .red u = colourSum L .red v
    · apply Or.inr
      cases h : (L.label u v).1 with
      | red => exact sep u v ⟨⟨edge,h⟩,rr⟩
      | blue => exact fun eq => blue u v ⟨⟨edge,h⟩,eq⟩
    · exact Or.inl rr
  · intro weak u v e
    exact (weak u v e.1.1).resolve_left (fun d => d e.2)

def forced (L : Labelling G) (gap : Nat) (i : V n) : Prop :=
  ∃ u v, touched L u ∧ ¬ touched L v ∧ HasColour L .blue u v ∧
    colourSum L .blue v = colourSum L .blue u + gap ∧ edgeId L u = i

def arc (L : Labelling G) (i j : V n) : Prop :=
  ∃ u v, touched L u ∧ touched L v ∧ HasColour L .blue u v ∧
    colourSum L .blue v = colourSum L .blue u + 1 ∧ edgeId L u = i ∧ edgeId L v = j

noncomputable def choice (high : V n → Prop) (i : V n) : Weight := by
  classical exact if high i then .two else .one

private theorem choiceLegal (high : V n → Prop) (i) :
    (choice high i).val = 1 ∨ (choice high i).val = 2 := by
  classical by_cases h : high i <;> simp [choice,h,Weight.val]

private theorem choice_two (high : V n → Prop) (i) :
    (choice high i).val = 2 ↔ high i := by
  classical by_cases h : high i <;> simp [choice,h,Weight.val]

private theorem choice_one (high : V n → Prop) (i) :
    (choice high i).val = 1 ↔ ¬ high i := by
  classical by_cases h : high i <;> simp [choice,h,Weight.val]

def Flipped (L K : Labelling G) (high : V n → Prop) : Prop :=
  frozen L K ∧ ∀ u v, Bad L u v → K.label u v = (.blue,choice high (edgeId L u))

private theorem realize (L : Labelling G) (matching : IsMatching (Bad L)) (high : V n → Prop) :
    ∃ K : Labelling G, Flipped L K high := by
  classical
  let K : Labelling G := ⟨fun u v => if Bad L u v then (.blue,choice high (lower u v)) else L.label u v,
    by intro u v; by_cases h : Bad L u v
       · simp [h,bad_rev L h,lower_symm u v]
       · have r : ¬Bad L v u := fun e => h (bad_rev L e)
         simp [h,r,L.symm u v]⟩
  exact ⟨K,(fun u v _ h => by simp [K,h]),(fun u v h => by simp [K,h,id_spec L matching h])⟩

private theorem extract (L K : Labelling G) (matching : IsMatching (Bad L)) (fix : frozen L K)
    (okay : proper K) : ∃ high, Flipped L K high := by
  classical
  let high := fun (i : V n) => (K.label i (mate L i)).2 = .two
  refine ⟨high,fix,?_⟩
  intro u v e
  have um := matching u _ _ (mate_spec L ⟨v,e⟩) e
  have vm := matching v _ _ (mate_spec L ⟨u,bad_rev L e⟩) (bad_rev L e)
  have id := id_spec L matching e
  have wh : high (edgeId L u) ↔ (K.label u v).2 = .two := by
    dsimp only [high]
    rw [id,lower]
    split
    · rw [um]
    · rw [vm,K.symm v u]
  have c := must_flip L K matching fix okay e
  apply Prod.ext c
  change (K.label u v).2 = choice high (edgeId L u)
  cases w : (K.label u v).2
  · have no : ¬ high (edgeId L u) := by intro t; simpa [w] using wh.mp t
    simp [choice,no]
  · simp [choice,wh.mpr w]

noncomputable def bonus (L : Labelling G) (high : V n → Prop) (u : V n) : Nat := by
  classical exact if touched L u then (choice high (edgeId L u)).val else 0

private theorem sums (L K : Labelling G) (matching : IsMatching (Bad L)) (unit : light L)
    {high} (fl : Flipped L K high) (u : V n) :
    colourSum K .red u = revisedRed L u ∧
    colourSum K .blue u = colourSum L .blue u + bonus L high u := by
  classical
  by_cases hu : touched L u
  · obtain ⟨v,e⟩ := hu
    have hu : touched L u := ⟨v,e⟩
    have oldB : ¬HasColour L .blue u v := fun h => by have eq := e.1.2.symm.trans h.2; contradiction
    have newB : HasColour K .blue u v := ⟨e.1.1,by rw [fl.2 _ _ e]⟩
    have newR : ¬ HasColour K .red u v := fun h => by have eq := newB.2.symm.trans h.2; contradiction
    have r := exchange L K matching fl.1 e .red
    have b := exchange L K matching fl.1 e .blue
    rw [amt_on _ e.1,unit _ _ e,amt_off _ newR] at r
    rw [amt_off _ oldB,amt_on _ newB,fl.2 _ _ e] at b
    simp only [revisedRed,indicator,bonus,if_pos hu,Weight.val] at *
    constructor <;> omega
  · simp [revisedRed,indicator,bonus,hu,untouched_sum L K fl.1 hu]

private def revisedBlue (L : Labelling G) (high : V n → Prop) : Prop :=
  ∀ u v, HasColour L .blue u v →
    colourSum L .blue u + bonus L high u ≠ colourSum L .blue v + bonus L high v

private theorem proper_iff (L K : Labelling G) (matching : IsMatching (Bad L)) (unit : light L)
    {high} (fl : Flipped L K high) :
    proper K ↔ residualRed L ∧ separated L ∧ revisedBlue L high := by
  classical
  have sameBonus {u v} (e : Bad L u v) : bonus L high u = bonus L high v := by
    have tu : touched L u := ⟨v,e⟩
    have tv : touched L v := ⟨u,bad_rev L e⟩
    simp [bonus,tu,tv,id_pair L matching e]
  have original {u v c} (e : HasColour K c u v) (no : ¬Bad L u v) : HasColour L c u v :=
    ⟨e.1,by rw [← fl.1 _ _ e.1 no]; exact e.2⟩
  have kept {u v c} (e : HasColour L c u v) (no : ¬Bad L u v) : HasColour K c u v :=
    ⟨e.1,by rw [fl.1 _ _ e.1 no]; exact e.2⟩
  have moved {u v} (e : Bad L u v) : HasColour K .blue u v := ⟨e.1.1,by rw [fl.2 _ _ e]⟩
  have notBad {u v} (e : HasColour L .blue u v) : ¬Bad L u v := by
    intro b; have h := e.2.symm.trans b.1.2; contradiction
  have ss := sums L K matching unit fl
  constructor
  · intro ok
    refine ⟨?_,?_,?_⟩
    · intro u v e no eq
      exact ok .red u v ⟨kept e no, by rwa [(ss u).1,(ss v).1]⟩
    · intro u v e eq
      exact ok .blue u v ⟨moved e,by rw [(ss u).2,(ss v).2,eq,sameBonus e]⟩
    · intro u v e eq
      exact ok .blue u v ⟨kept e (notBad e),by rwa [(ss u).2,(ss v).2]⟩
  · rintro ⟨rr,sep,bb⟩ c u v ⟨edge,equal⟩
    cases c with
    | red =>
      have no : ¬Bad L u v := by intro e; have h := edge.2.symm.trans (moved e).2; contradiction
      exact rr u v (original edge no) no (by rwa [← (ss u).1,← (ss v).1])
    | blue =>
      rw [(ss u).2,(ss v).2] at equal
      by_cases b : Bad L u v
      · rw [sameBonus b] at equal
        exact sep u v b (by omega)
      · exact bb u v (original edge b) equal

private def controls (L : Labelling G) (high : V n → Prop) : Prop :=
  (∀ i, forced L 1 i → high i) ∧ (∀ i, forced L 2 i → ¬high i) ∧
  (∀ i j, arc L i j → high i → high j)

private theorem controls_iff (L : Labelling G) (blue : BlueProper L) (high : V n → Prop) :
    revisedBlue L high ↔ controls L high := by
  classical
  let B := colourSum L .blue
  let t := fun u => (choice high (edgeId L u)).val
  have old {u v} (e : HasColour L .blue u v) : B u ≠ B v :=
    fun eq => blue u v ⟨e,eq⟩
  have pos {u} (h : touched L u) : bonus L high u = t u := by simp [bonus,h,t]
  have zero {u} (h : ¬touched L u) : bonus L high u = 0 := by simp [bonus,h]
  have legal (u) : t u = 1 ∨ t u = 2 := choiceLegal _ _
  have tw (u) : t u = 2 ↔ high (edgeId L u) := choice_two _ _
  have on (u) : t u = 1 ↔ ¬high (edgeId L u) := choice_one _ _
  constructor
  · intro good
    have out {u v} (hu : touched L u) (hv : ¬touched L v) (e : HasColour L .blue u v) :
        (B v = B u + 1 → t u = 2) ∧ (B v = B u + 2 → t u = 1) := by
      apply (DefectClosure.outside_iff (legal u)).mp
      simpa [B,pos hu,zero hv] using good u v e
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨u,v,hu,hv,e,gap,rfl⟩
      exact (tw u).mp ((out hu hv e).1 gap)
    · rintro _ ⟨u,v,hu,hv,e,gap,rfl⟩
      exact (on u).mp ((out hu hv e).2 gap)
    · rintro _ _ ⟨u,v,hu,hv,e,gap,rfl,rfl⟩ h
      have diff : B u+t u ≠ B v+t v := by simpa [B,pos hu,pos hv] using good u v e
      have a := (DefectClosure.gap_iff (old e) (legal u) (legal v)).mp diff
      exact (tw v).mp (a.1 gap ((tw u).mpr h))
  · rintro ⟨hard,soft,imp⟩
    have out {u v} (hu : touched L u) (hv : ¬touched L v) (e : HasColour L .blue u v) :
        B u + t u ≠ B v := by
      apply (DefectClosure.outside_iff (legal u)).mpr
      exact ⟨fun gap => (tw u).mpr (hard _ ⟨u,v,hu,hv,e,gap,rfl⟩),
        fun gap => (on u).mpr (soft _ ⟨u,v,hu,hv,e,gap,rfl⟩)⟩
    intro u v e
    by_cases hu : touched L u <;> by_cases hv : touched L v
    · rw [pos hu,pos hv]
      apply (DefectClosure.gap_iff (old e) (legal u) (legal v)).mpr
      exact ⟨fun gap h => (tw v).mpr (imp _ _ ⟨u,v,hu,hv,e,gap,rfl,rfl⟩ ((tw u).mp h)),
        fun gap h => (tw u).mpr (imp _ _ ⟨v,u,hv,hu,edge_rev L e,gap,rfl,rfl⟩ ((tw v).mp h))⟩
    · simpa [pos hu,zero hv,B] using out hu hv e
    · simpa [pos hv,zero hu,B] using (out hv hu (edge_rev L e)).symm
    · simpa [zero hu,zero hv,B] using old e

/-- A proper labelling of the same graph, changing only the original red
conflict matching, exists exactly when the residual red edges and the moved
edge endpoints pass their sum tests, and no forced-two edge can reach a
forced-one edge through the blue unit-gap implications. -/
theorem repair_iff (L : Labelling G) (blue : BlueProper L) (matching : IsMatching (Bad L))
    (unit : light L) :
    (∃ K : Labelling G, frozen L K ∧ proper K) ↔
      residualRed L ∧ separated L ∧
      ¬ ∃ i j, forced L 1 i ∧ DefectClosure.Reach (arc L) i j ∧ forced L 2 j := by
  constructor
  · rintro ⟨K,fix,ok⟩
    obtain ⟨high,fl⟩ := extract L K matching fix ok
    obtain ⟨rr,sep,bb⟩ := (proper_iff L K matching unit fl).mp ok
    exact ⟨rr,sep,(DefectClosure.solvable_iff _ _ _).mp ⟨high,(controls_iff L blue high).mp bb⟩⟩
  · rintro ⟨rr,sep,no⟩
    obtain ⟨high,con⟩ := (DefectClosure.solvable_iff _ _ _).mpr no
    obtain ⟨K,fl⟩ := realize L matching high
    exact ⟨K,fl.1,(proper_iff L K matching unit fl).mpr
      ⟨rr,sep,(controls_iff L blue high).mpr con⟩⟩

end Formal22.GlobalRecolour
