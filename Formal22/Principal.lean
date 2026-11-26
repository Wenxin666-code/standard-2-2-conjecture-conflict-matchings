import Formal22.Assembly
import Formal22.ForestChoice

/-! The principal reduction. Its hypotheses are propositions, never project axioms. -/
namespace Formal22.Principal
open Graph Assembly

/-- The ordinary 1–2 total-weighting consequence of Deng–Qiu, for every
symmetric loopless edge relation, including isolates. -/
def TotalWeightingLaw : Prop :=
  ∀ n (E : Rel n), (∀ u v, E u v ↔ E v u) → (∀ u, ¬E u u) →
    ∃ (a : Fin n → Weight) (w : Fin n → Fin n → Weight), (∀ u v, w u v = w v u) ∧
      ∀ u v, E u v → (a u).val + BlueComponents.localSum E w u ≠
        (a v).val + BlueComponents.localSum E w v

/-- Lemma 2.2, stated without reference to the desired red labelling. -/
def BlueRepairLaw : Prop :=
  ∀ n (B F : Rel n) (U : VertexSet n),
    (∀ u v, B u v ↔ B v u) → (∀ u, ¬B u u) →
    (∀ u v, B u v → ((U u ∧ ¬U v) ∨ (¬U u ∧ U v))) →
    (∀ u v, F u v ↔ F v u) → (∀ u, ¬F u u) → (∀ u v, F u v → ¬U u ∧ ¬U v) →
    (∀ u, U u → ∃ v, B u v ∧ ∃ z, F v z) →
    ∃ (B' : Rel n) (w : Fin n → Fin n → Weight),
      (∀ u v, B' u v ↔ B' v u) ∧ (∀ u v, w u v = w v u) ∧
      (∀ u v, B u v → B' u v) ∧ (∀ u v, B' u v → B u v ∨ F u v) ∧
      ∀ u v, B' u v → BlueComponents.localSum B' w u ≠ BlueComponents.localSum B' w v

/-- One-shore forest theorem in the edge-relation interface used for assembly. -/
def ForestLaw : Prop :=
  ∀ n (D : Rel n) (X : VertexSet n) (p : Fin n → Nat),
    (∀ u v, D u v ↔ D v u) → (∀ u, ¬D u u) → ForestChoice.Forest D →
    (∀ u v, D u v → ((X u ∧ ¬ X v) ∨ (¬ X u ∧ X v))) → (∀ v, ¬X v → p v = 0) →
    ∃ wd : Fin n → Fin n → Weight, (∀ u v, wd u v = wd v u) ∧
      ∀ x y, D x y →
        p x + BlueComponents.localSum D wd x = p y + BlueComponents.localSum D wd y →
          p x = 0 ∧ ∀ z, D x z → y = z

private theorem card_eq_size {n} (S : Fin n → Prop) : Finite.card S = ForestChoice.size S := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if S 0 then 1 else 0) + Finite.card (fun i => S i.succ) =
      (if S 0 then 1 else 0) + ForestChoice.size (fun i => S i.succ)
    rw [ih]

theorem redMatching_from_parts (totalLaw : TotalWeightingLaw) (repair : BlueRepairLaw)
    (forestLaw : ForestLaw) : RedMatchingStatement := by
  classical
  intro n G
  obtain ⟨X,Y,⟨ix,mx⟩,adm,my⟩ := ForestChoice.exists_shores G
  let U : VertexSet n := fun v => ¬X v ∧ ¬Y v
  let I : Rel n := fun u v => G.adj u v = true ∧ U u ∧ U v
  let F := ForestChoice.cross G X Y
  have apartX {u} (h : X u) : ¬U u := fun q => q.1 h
  have apartY {u} (h : Y u) : ¬U u := fun q => q.2 h
  have sg (u v : Fin n) : (G.adj u v = true) ↔ G.adj v u = true := by rw [G.symm u v]
  have isym (u v) : I u v ↔ I v u := by simp only [I,sg u v,and_comm (a := U u)]
  have iloop (u) : ¬I u u := fun e => by have q := e.1; simp [G.loopless] at q
  obtain ⟨a,wi,swi,insideGood⟩ := totalLaw _ I isym iloop
  let score := fun u => (a u).val + BlueComponents.localSum I wi u
  have maximum : MaximumIndependent G X := by
    refine ⟨fun u v xu xv => by simpa using ix xu xv,?_⟩
    intro S h
    rw [card_eq_size,card_eq_size]
    exact mx S (fun {u v} su sv => by simp [h u v su sv])
  obtain ⟨host,hosts,distinct⟩ := layerHostAssignment G X U score maximum
    (fun v hv => hv.1) (fun u v hu hv adj => insideGood u v ⟨adj,hu,hv⟩)
  have apart u (h : U u) : ¬ U (host u) := apartX (hosts u h).1
  have fsym (u v) : F u v ↔ F v u := by
    dsimp [F,ForestChoice.cross]
    rw [sg u v]
    constructor <;> rintro ⟨h,(⟨l,r⟩|⟨l,r⟩)⟩
    all_goals first | exact ⟨h,.inr ⟨r,l⟩⟩ | exact ⟨h,.inl ⟨r,l⟩⟩
  have fl (u) : ¬F u u := fun f => by have e := f.1; simp [G.loopless] at e
  have fa (u v) (e : F u v) : ¬U u ∧ ¬U v := by
    rcases e.2 with ⟨xu,yv⟩|⟨yu,xv⟩
    · exact ⟨apartX xu,apartY yv⟩
    · exact ⟨apartY yu,apartX xv⟩
  have spSym (u v) : Spoke U host u v ↔ Spoke U host v u := or_comm
  let B : Rel n := fun u v => G.adj u v = true ∧ ¬I u v ∧ ¬Spoke U host u v ∧ ¬F u v
  have bs (u v) : B u v ↔ B v u := by simp only [B,sg u v,isym u v,spSym u v,fsym u v]
  have bl (u) : ¬B u u := fun f => by have e := f.1; simp [G.loopless] at e
  have bc (u v) (e : B u v) : (U u ∧ ¬U v) ∨ (¬U u ∧ U v) := by
    have ⟨edge,ni,_,nf⟩ := e
    by_cases hu : U u <;> by_cases hv : U v
    · exact (ni ⟨edge,hu,hv⟩).elim
    · exact .inl ⟨hu,hv⟩
    · exact .inr ⟨hu,hv⟩
    · have ends (z) (out : ¬U z) : X z ∨ Y z := by
        by_cases x : X z
        · exact .inl x
        · exact .inr (Classical.byContradiction (fun y => out ⟨x,y⟩))
      rcases ends u hu with xu|yu <;> rcases ends v hv with xv|yv
      · exact (ix xu xv edge).elim
      · exact (nf ⟨edge,.inl ⟨xu,yv⟩⟩).elim
      · exact (nf ⟨edge,.inr ⟨yu,xv⟩⟩).elim
      · exact (adm.2.1 yu yv edge).elim
  have active (u) (hu : U u) : ∃ v, B u v ∧ ∃ z, F v z := by
    obtain ⟨v,ne,xy,edge,av⟩ := ForestChoice.active_blue_neighbor ix mx adm my
      u (host u) hu.1 hu.2 (hosts u hu).1
    have out : ¬U v := xy.elim apartX apartY
    refine ⟨v,⟨edge,fun e => out e.2.2,?_,fun e => (fa _ _ e).1 hu⟩,av⟩
    rintro (⟨_,eq⟩|⟨hv,_⟩)
    · exact ne eq.symm
    · exact out hv
  obtain ⟨E,wb,es,swb,extendB,allowed,good⟩ := repair _ B F U bs bl bc fsym fl fa active
  let D : Rel n := fun u v => F u v ∧ ¬E u v
  have ds (u v) : D u v ↔ D v u := by simp only [D,fsym u v,es u v]
  have df : ForestChoice.Forest D := by
    intro S core
    apply adm.2.2 S
    refine ⟨core.1,?_⟩
    intro u su
    obtain ⟨v,z,ne,sv,sz,uv,uz⟩ := core.2 u su
    exact ⟨v,z,ne,sv,sz,uv.1,uz.1⟩
  have cuts (u v) (e : D u v) : (X u ∧ ¬X v) ∨ (¬X u ∧ X v) := by
    rcases e.1.2 with ⟨xu,yv⟩|⟨yu,xv⟩
    · exact .inl ⟨xu,fun xv => adm.1 xv yv⟩
    · exact .inr ⟨fun xu => adm.1 xu yu,xv⟩
  let p := fun x => if X x then rowSum (spokeWeight U host a) x else 0
  have hostLoad (v) (outside : ¬U v) : p v = rowSum (spokeWeight U host a) v := by
    by_cases xv : X v
    · simp [p,xv]
    · have z (u) : spokeWeight U host a v u = 0 := by
        have no : ¬(U u ∧ host u = v) := fun h => xv (h.2 ▸ (hosts u h.1).1)
        simp [spokeWeight,outside,no]
      simp [p,xv,empty_row _ _ z]
  obtain ⟨wd,swd,wgood⟩ := forestLaw _ D X p ds (fun _ d => fl _ d.1) df cuts
    (fun v nv => by simp [p,nv])
  apply Assembly.finish U host I D E wi wd wb a isym ds es swi swd swb apart
    (fun _ _ e => e.2) (fun u v e => fa u v e.1)
  · intro u v
    constructor
    · intro edge
      by_cases hi : I u v
      · exact .inl hi
      by_cases hs : Spoke U host u v
      · exact .inr (.inl hs)
      by_cases blue : E u v
      · exact .inr (.inr (.inr blue))
      by_cases hf : F u v
      · exact .inr (.inr (.inl ⟨hf,blue⟩))
      · exact (blue (extendB u v ⟨edge,hi,hs,hf⟩)).elim
    · rintro (hi | (⟨hu,e⟩|⟨hv,e⟩) | hd | hb)
      · exact hi.1
      · exact e ▸ (hosts u hu).2
      · exact (sg v u).mp (e ▸ (hosts v hv).2)
      · exact hd.1.1
      · exact (allowed u v hb).elim And.left And.left
  · intro u v hb hr
    rcases hr with hi|hs|hd
    · rcases allowed u v hb with init|f
      · exact init.2.1 hi
      · exact (fa u v f).1 hi.2.1
    · rcases allowed u v hb with init|f
      · exact init.2.2.1 hs
      · rcases hs with ⟨hu,_⟩|⟨hv,_⟩
        · exact (fa u v f).1 hu
        · exact (fa u v f).2 hv
    · exact hd.2 hb
  · exact good
  · exact insideGood
  · exact distinct
  · intro x y e eq
    have out := fa x y e.1
    have e' := wgood x y e (by simpa only [hostLoad x out.1,hostLoad y out.2] using eq)
    exact ⟨(hostLoad x out.1).symm.trans e'.1,e'.2⟩

end Formal22.Principal
