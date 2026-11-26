import Formal22.TotalLinks
import Formal22.TotalSaturation

/-! The descending stages realizing the score classes of Deng–Qiu by increments
on vertices and edges. An unsatisfied vertex of score above k has enough already
selected edges to lower-scoring neighbors to account for its distance from k. -/
namespace Formal22.Total
open Graph
variable {n : Nat}

private noncomputable def lowerCount (c : Fin n → Nat) (H : Fin n → Fin n → Prop)
    (u : Fin n) := Finite.card (fun v => H u v ∧ c v < c u)

private def Hungry (b c : Fin n → Nat) (k : Nat) (V : Fin n → Prop)
    (H : Fin n → Fin n → Prop) (u : Fin n) :=
  k < c u ∧ spent V H u < c u - b u

private structure Stage (G : Simple n) (b c : Fin n → Nat) (k : Nat)
    (V : Fin n → Prop) (H : Fin n → Fin n → Prop) : Prop where
  state : BoundedState G (fun u => k<c u) (fun u => c u-b u) V H
  dist : ∀ u,Hungry b c k V H u → c u ≤ k+1+lowerCount c H u

private theorem prepare {G : Simple n} {b c : Fin n → Nat} {k : Nat}
    {V : Fin n → Prop} {H : Fin n → Fin n → Prop} (old : Stage G b c k V H) :
    ∃ W K, Stage G b c k W K ∧ ∀ u, Hungry b c k W K u →
      Finite.card (fun v => Hungry b c k W K v ∧ c u<c v ∧ G.adj u v=true) + 1 + b u ≤ k := by
  classical
  obtain ⟨W,K,state,mv,me,fullV,fullE⟩ := saturate G _ _ V H old.state
  have hs : Stage G b c k W K := by
    refine ⟨state,?_⟩
    intro u hu
    have mono := spent_mono mv me u
    have h := old.dist u ⟨hu.1,Nat.lt_of_le_of_lt mono hu.2⟩
    have low := Finite.card_mono (p:=fun v => H u v ∧ c v<c u)
      (q:=fun v => K u v ∧ c v<c u) (fun v ⟨uv,rank⟩ => ⟨me u v uv,rank⟩)
    unfold lowerCount at *
    omega
  refine ⟨W,K,hs,?_⟩
  intro u hu
  let upper := fun v => Hungry b c k W K v ∧ c u<c v ∧ G.adj u v=true
  let lower := fun v => K u v ∧ c v<c u
  have both := Finite.card_union upper lower (fun v hv hl => by
    have a := hv.2.1
    have d := hl.2
    omega)
  have mono := Finite.card_mono (p:=fun v => upper v ∨ lower v) (q:=K u) (by
    intro v hv
    rcases hv with ⟨hun,_,edge⟩|⟨uv,_⟩
    · exact fullE u v hu.1 hun.1 hu.2 hun.2 edge
    · exact uv)
  have light := hu.2
  have wu := fullV u hu.1 hu.2
  have spent_eq : spent W K u = 1+Finite.card (K u) := by simp [spent,wu]
  have limit := hs.dist u hu
  change c u ≤ k+1+Finite.card lower at limit
  change Finite.card upper+1+b u ≤ k
  omega

private theorem step {G : Simple n} {b c : Fin n → Nat} (levels : ScoreLevels G b c)
    {k : Nat} {V : Fin n → Prop} {H : Fin n → Fin n → Prop} (old : Stage G b c (k+1) V H) :
    ∃ W K, Stage G b c k W K := by
  classical
  let i := k+1
  obtain ⟨W,K,sat,bound⟩ := prepare old
  let U := Hungry b c i W K
  let I := fun u => c u=i
  have clients (u) (hu : U u) : i < c u := hu.1
  have maxI (T : Fin n→Prop) (sub : ∀u,T u → I u ∨ U u) (ind : Independent G T) :
      mass (fun u => i-b u) T ≤ mass (fun u => i-b u) I := by
    apply levels.maximum i T _ ind
    intro u hu
    rcases sub u hu with iu|uu
    · have base := levels.lower u
      change c u = i at iu
      omega
    · have h := bound u uu
      have high := clients u uu
      change _ + 1 + b u ≤ i at h
      omega
  have indep : Independent G I := by
    intro u v iu iv
    cases e : G.adj u v with
    | false => rfl
    | true => exact (levels.proper u v e (iu.trans iv.symm)).elim
  obtain ⟨host,choose,cap⟩ := wellStarCover G I U (fun u => i-b u) c indep
    (fun u iu hu => by have high := clients u hu; change c u=i at iu; omega)
    maxI (fun u v _ _ => levels.proper u v) (fun u hu => by
      have h := bound u hu
      change Finite.card (fun v => U v ∧ c u<c v ∧ G.adj u v=true)+1+b u ≤ i at h
      change Finite.card (fun v => U v ∧ c u<c v ∧ G.adj u v=true)+1 ≤ i-b u
      omega)
  let L := addLinks K U host
  have atHost (u) (hu : U u) : c (host u)=i := (choose u hu).1
  have high (u v) (hv : K u v) : i < c u := sat.state.sourceAllowed u v hv
  have target (u v) (hv : K u v) : i < c v := high v u (sat.state.symm u v hv)
  have grow (u) (hu : U u) : spent W L u = spent W K u+1 := by
    have e := links_client (H:=K) clients atHost target hu
    unfold spent
    change _ + Finite.card (addLinks K U host u) = _
    rw [e]
    omega
  have mono (u) : spent W K u ≤ spent W L u :=
    spent_mono (fun _ h => h) (fun _ _ h => Or.inl h) u
  refine ⟨W,L,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro u hu
    have h := sat.state.vertexAllowed u hu
    omega
  · intro u v e
    rcases e with e|⟨hu,ev⟩|⟨hv,eu⟩
    · exact Or.inl (sat.state.symm u v e)
    · exact Or.inr (Or.inr ⟨hu,ev⟩)
    · exact Or.inr (Or.inl ⟨hv,eu⟩)
  · intro u v e
    rcases e with e|⟨hu,rfl⟩|⟨hv,rfl⟩
    · exact sat.state.edge u v e
    · exact (choose u hu).2
    · rw [G.symm]
      exact (choose v hv).2
  · intro u v e
    rcases e with e|⟨hu,_⟩|⟨hv,eu⟩
    · have h := high u v e
      dsimp [i] at h
      omega
    · have h := clients u hu
      dsimp [i] at h
      omega
    · rw [eu,atHost v hv]
      exact Nat.lt_succ_self k
  · intro u
    by_cases hu : U u
    · have h := hu.2
      rw [grow u hu]
      omega
    by_cases iu : c u=i
    · have notW : ¬W u := by
        intro wu
        have h := sat.state.vertexAllowed u wu
        change i<c u at h
        omega
      have row := links_host (host:=host) clients high iu
      have h := cap u
      change Finite.card (fun v => U v ∧ host v=u) ≤ i - b u at h
      simpa only [spent,L,if_neg notW,Nat.zero_add,row,iu] using h
    · have row := links_other (H:=K) atHost hu iu
      have same : spent W L u = spent W K u := by simp only [spent,L,row]
      rw [same]
      exact sat.state.cap u
  · intro u hun
    have hnew := hun.1
    have room := hun.2
    change k<c u at hnew
    by_cases above : i<c u
    · have before : U u := ⟨above,Nat.lt_of_le_of_lt (mono u) room⟩
      have pre := sat.dist u before
      have extra := links_lower_grows clients atHost target before
      change lowerCount c K u < lowerCount c L u at extra
      change c u ≤ i+1+lowerCount c K u at pre
      dsimp [i] at pre
      omega
    · dsimp [i] at above
      omega

private theorem initial (G : Simple n) (b c : Fin n → Nat) (top : Nat)
    (upper : ∀u,c u ≤ top) :
    Stage G b c top (fun _ => False) (fun _ _ => False) := by
  refine ⟨⟨fun _ h => h.elim,fun _ _ h => h.elim,fun _ _ h => h.elim,fun _ _ h => h.elim,?_⟩,?_⟩
  · intro u
    simp [spent,Finite.card_empty (p:=fun _ : Fin n => False) (fun _ h => h)]
  · intro u hu
    have high := hu.1
    have h := upper u
    omega

private theorem descend {G : Simple n} {b c : Fin n → Nat} (levels : ScoreLevels G b c)
    (k : Nat) {V H} (s : Stage G b c k V H) : ∃ W K,Stage G b c 0 W K := by
  induction k generalizing V H with
  | zero => exact ⟨V,H,s⟩
  | succ k ih =>
    obtain ⟨W,K,st⟩ := step levels s
    exact ih st

/-- Every positive base score on a finite simple graph admits vertex and edge
increments from {0,1} which make all adjacent scores distinct. -/
theorem exactScoreSpending (G : Simple n) (b : Fin n → Nat) (hb : ∀u,0 < b u) :
    ∃ (c : Fin n→Nat) (V : Fin n→Prop) (H : Fin n→Fin n→Prop),
      ScoreLevels G b c ∧ (∀u v,H u v → H v u) ∧ (∀u v,H u v → G.adj u v=true) ∧
      ∀u, b u + spent V H u = c u := by
  classical
  obtain ⟨c,levels⟩ := existsScoreLevels G b
  let top := mass c (fun _ => True)
  have upper (u) : c u ≤ top := by
    rw [← mass_singleton c u]
    exact mass_mono _ (fun _ _ => trivial)
  obtain ⟨V,H,zero⟩ := descend levels top (initial G b c top upper)
  obtain ⟨W,K,s,bound⟩ := prepare zero
  refine ⟨c,W,K,levels,s.state.symm,s.state.edge,?_⟩
  intro u
  have low := levels.lower u
  have pos := hb u
  have cap := s.state.cap u
  change spent W K u ≤ c u - b u at cap
  have filled : ¬spent W K u < c u-b u := by
    intro hungry
    have h := bound u ⟨by omega,hungry⟩
    omega
  omega

end Formal22.Total
