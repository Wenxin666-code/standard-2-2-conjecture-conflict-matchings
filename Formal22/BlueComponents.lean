import Formal22.RedMatching

/-! Joining initial blue components by permitted edges. All relations and weights
use the same vertex type; isolated vertices participate in the construction. -/
namespace Formal22.BlueComponents

abbrev Rel (n : Nat) := Fin n → Fin n → Prop

inductive Reach {V : Type} (D : V → V → Prop) : V → V → Prop where
  | refl (u) : Reach D u u
  | step {u v w} : Reach D u v → D v w → Reach D u w

theorem Reach.trans {D : V → V → Prop} {u v w} (h : Reach D u v) (k : Reach D v w) :
    Reach D u w := by
  induction k with
  | refl => exact h
  | step _ e ih => exact .step ih e

theorem Reach.edge {D : V → V → Prop} {u v} (h : D u v) : Reach D u v :=
  .step (.refl _) h

theorem Reach.flip {D : V → V → Prop} (sym : ∀ u v, D u v → D v u)
    {u v} (p : Reach D u v) : Reach D v u := by
  induction p with
  | refl => exact .refl _
  | step _ e ih => exact (Reach.edge (sym _ _ e)).trans ih

theorem Reach.mono {D E : V → V → Prop} (sub : ∀ u v, D u v → E u v)
    {u v} (h : Reach D u v) : Reach E u v := by
  induction h with
  | refl => exact .refl _
  | step _ e ih => exact .step ih (sub _ _ e)

def Pair {V : Type} (a b u v : V) := (u=a ∧ v=b) ∨ (u=b ∧ v=a)

private theorem pair_swap {a b u v : V} (e : Pair a b u v) : Pair a b v u := by
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

def Add {n} (D : Rel n) (a b : Fin n) : Rel n := fun u v => D u v ∨ Pair a b u v

private theorem untouched_path {n} {D : Rel n} {a b u v}
    (na : ¬Reach D u a) (nb : ¬Reach D u b) (h : Reach (Add D a b) u v) : Reach D u v := by
  induction h with
  | refl => exact .refl _
  | step _ e ih =>
    rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .step ih e
    · exact False.elim (na ih)
    · exact False.elim (nb ih)

def Bipartite {n} (D : Rel n) : Prop :=
  ∃ side : Fin n → Bool, ∀ u v, D u v → side u ≠ side v

private theorem add_bipartite {n} {D : Rel n} (sym : ∀ u v, D u v → D v u)
    (bi : Bipartite D) {a b} (sep : ¬Reach D a b) : Bipartite (Add D a b) := by
  classical
  obtain ⟨s,hs⟩ := bi
  by_cases same : s a = s b
  · let t := fun v => if Reach D b v then !(s v) else s v
    have na : ¬Reach D b a := fun h => sep (h.flip sym)
    have diff : t a ≠ t b := by simp [t,na, Reach.refl, same]
    refine ⟨t,?_⟩
    intro u v e
    rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have iff : Reach D b u ↔ Reach D b v :=
        ⟨fun path => .step path e, fun path => .step path (sym _ _ e)⟩
      by_cases hu : Reach D b u
      · simpa [t, hu, iff.mp hu] using hs u v e
      · have no : ¬ Reach D b v := fun h => hu (iff.mpr h)
        simpa [t,hu,no] using hs u v e
    · exact diff
    · exact Ne.symm diff
  · refine ⟨s,?_⟩
    rintro u v (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact hs _ _ e
    · exact same
    · exact Ne.symm same

/-- Sum of weights of exactly the edges incident in D. -/
noncomputable def localSum {n} (D : Rel n) (w : Fin n → Fin n → Graph.Weight) (v : Fin n) : Nat := by
  classical exact (List.ofFn (fun i => if D v i then (w v i).val else 0)).sum

/-- The component of u has a symmetric 1,2-weighting distinguishing all its edges. -/
def GoodAt {n} (D : Rel n) (u : Fin n) : Prop :=
  ∃ w : Fin n → Fin n → Graph.Weight, (∀ v z, w v z = w z v) ∧
    ∀ v z, Reach D u v → D v z → localSum D w v ≠ localSum D w z

private theorem good_move {n} {D : Rel n} {a b} (h : Reach D b a) (g : GoodAt D a)
    (sym : ∀ u v, D u v → D v u) : GoodAt D b := by
  obtain ⟨w,hw,good⟩ := g
  exact ⟨w,hw,fun _ _ path e => good _ _ ((h.flip sym).trans path) e⟩

private theorem sum_eq_on_row {n} {D E : Rel n} (w : Fin n → Fin n → Graph.Weight)
    (v : Fin n) (same : ∀ z, D v z ↔ E v z) : localSum D w v = localSum E w v := by
  classical
  unfold localSum
  congr 2
  funext z
  by_cases h : D v z
  · simp [h,(same z).mp h]
  · have ne : ¬ E v z := fun hz => h ((same z).mpr hz)
    simp [h,ne]

/-- The specific bridge consequence needed from the bipartite weighting classification:
the component containing a bridge and a second distinct edge admits a proper weighting. -/
def BridgeCriterion (n : Nat) : Prop :=
  ∀ (D : Rel n), (∀ u v, D u v → D v u) → (∀ u, ¬D u u) → Bipartite D →
  ∀ a b, D a b →
    (¬Reach (fun x y => D x y ∧ ¬Pair a b x y) a b) →
    (∃ x y, Reach D a x ∧ D x y ∧ ¬Pair a b x y) → GoodAt D a

/-- Original rows, throughout this whole component, are unchanged. -/
def OriginalAt {n} (B D : Rel n) (root : Fin n) :=
  ∀ v, Reach D root v → ∀ z, D v z ↔ B v z

private structure Invariant {n} (B F D : Rel n) : Prop where
  sym : ∀ u v, D u v → D v u
  loopless : ∀ u, ¬D u u
  sub : ∀ u v, B u v → D u v
  allowed : ∀ u v, D u v → B u v ∨ F u v
  bi : Bipartite D
  reason : ∀ u, GoodAt D u ∨ OriginalAt B D u

private theorem joined {n} {B F D : Rel n} (old : Invariant B F D)
    (fsym : ∀ u v, F u v → F v u) (twz : BridgeCriterion n)
    {a b} (ab : F a b) (sep : ¬Reach D a b)
    (incident : (∃ z, B a z) ∨ (∃ z, B b z)) : Invariant B F (Add D a b) := by
  classical
  let E := Add D a b
  have grow : ∀ u v, D u v → E u v := fun _ _ h => Or.inl h
  have symE : ∀ u v, E u v → E v u := by
    intro u v h
    exact h.elim (fun e => Or.inl (old.sym _ _ e)) (fun e => Or.inr (pair_swap e))
  have anti : a ≠ b := fun eq => sep (eq ▸ Reach.refl _)
  have loopE : ∀ u, ¬E u u := by
    rintro u (h|⟨e₁,e₂⟩|⟨e₁,e₂⟩)
    · exact old.loopless u h
    · exact anti (e₁.symm.trans e₂)
    · exact anti (e₂.symm.trans e₁)
  have bip := add_bipartite old.sym old.bi sep
  have eab : E a b := Or.inr (Or.inl ⟨rfl,rfl⟩)
  have bridge : ¬Reach (fun x y => E x y ∧ ¬Pair a b x y) a b := by
    intro path
    exact sep (path.mono (fun _ _ h => h.1.resolve_right h.2))
  have second : ∃ x y, Reach E a x ∧ E x y ∧ ¬Pair a b x y := by
    have nopair (x y) (e : D x y) : ¬Pair a b x y := by
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact sep (Reach.edge e)
      · exact sep (Reach.edge (old.sym _ _ e))
    rcases incident with ⟨z,az⟩ | ⟨z,bz⟩
    · exact ⟨a,z,.refl _,grow _ _ (old.sub _ _ az),nopair _ _ (old.sub _ _ az)⟩
    · exact ⟨b,z,Reach.edge eab,grow _ _ (old.sub _ _ bz),nopair _ _ (old.sub _ _ bz)⟩
  have fixed := twz E symE loopE bip a b eab bridge second
  refine ⟨symE,loopE,fun u v e => grow u v (old.sub u v e),?_,bip,?_⟩
  · rintro u v (e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact old.allowed u v e
    · exact Or.inr ab
    · exact Or.inr (fsym _ _ ab)
  · intro root
    by_cases merged : Reach E root a
    · exact Or.inl (good_move merged fixed symE)
    · have na : ¬Reach D root a := fun p => merged (p.mono grow)
      have nb : ¬Reach D root b := fun p => merged (.step (p.mono grow) (symE _ _ eab))
      have same (v) (path : Reach E root v) (z) : E v z ↔ D v z := by
        refine ⟨?_,grow _ _⟩
        rintro (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact e
        · exact False.elim (merged path)
        · exact False.elim (merged (.step path (symE _ _ eab)))
      rcases old.reason root with ⟨w,hw,good⟩ | original
      · left
        refine ⟨w,hw,?_⟩
        intro v z path edge
        rw [sum_eq_on_row w v (same v path), sum_eq_on_row w z (same z (.step path edge))]
        exact good _ _ (untouched_path na nb path) ((same _ path _).mp edge)
      · right
        exact fun v path z => (same v path z).trans (original v (untouched_path na nb path) z)

private def Eligible {n} (B F : Rel n) (a b : Fin n) : Prop :=
  F a b ∧ ((∃ z, B a z) ∨ (∃ z, B b z))

private theorem process {n} {B F : Rel n} (fsym : ∀ u v, F u v → F v u)
    (twz : BridgeCriterion n) (edges : List (Fin n × Fin n)) (D : Rel n)
    (start : Invariant B F D) :
    ∃ E : Rel n, Invariant B F E ∧ (∀ u v, D u v → E u v) ∧
      ∀ a b, (a,b) ∈ edges → Eligible B F a b → Reach E a b := by
  classical
  induction edges generalizing D with
  | nil => exact ⟨D,start,fun _ _ e => e,by simp⟩
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    have one : ∃ D' : Rel n, Invariant B F D' ∧ (∀ u v, D u v → D' u v) ∧
        (Eligible B F a b → Reach D' a b) := by
      by_cases merge : Eligible B F a b ∧ ¬Reach D a b
      · rcases merge with ⟨⟨f,inc⟩,sep⟩
        exact ⟨Add D a b, joined start fsym twz f sep inc, fun _ _ h => Or.inl h,
          fun _ => Reach.edge (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
      · exact ⟨D,start,fun _ _ h => h,fun ok => Classical.byContradiction (fun no => merge ⟨ok,no⟩)⟩
    obtain ⟨D',inv,grow,new⟩ := one
    obtain ⟨E,done,more,covers⟩ := ih D' inv
    refine ⟨E,done,fun u v h => more u v (grow u v h),?_⟩
    intro u v mem legal
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      exact (new legal).mono more
    · exact covers _ _ tail legal

def Closed {n} (F D : Rel n) (root : Fin n) : Prop :=
  ∀ u v, Reach D root u → F u v → Reach D root v

theorem original_reach_iff {n} {B D : Rel n} {root : Fin n}
    (sub : ∀ u v, B u v → D u v) (original : OriginalAt B D root) (v : Fin n) :
    Reach D root v ↔ Reach B root v := by
  refine ⟨?_,fun p => p.mono sub⟩
  intro p
  induction p with
  | refl => exact .refl _
  | step path edge ih => exact .step ih ((original _ path _).mp edge)

/-- Add only available edges. Every component then either is properly 1,2-weightable
or coincides with an original component closed under all available edges. -/
theorem glueBlueComponents {n} (B F : Rel n) (sym : ∀ u v, B u v → B v u)
    (loop : ∀ u, ¬B u u) (bi : Bipartite B) (fsym : ∀ u v, F u v → F v u)
    (twz : BridgeCriterion n) :
    ∃ D : Rel n, (∀ u v, D u v → D v u) ∧ (∀ u, ¬D u u) ∧ Bipartite D ∧
      (∀ u v, B u v → D u v) ∧ (∀ u v, D u v → B u v ∨ F u v) ∧
      ∀ root, GoodAt D root ∨ (OriginalAt B D root ∧ Closed F D root) := by
  classical
  let vs := List.finRange n
  have mem (v : Fin n) : v ∈ vs := List.mem_ofFn.mpr ⟨v,rfl⟩
  let pairs := vs.flatMap (fun u => vs.map (fun v => (u,v)))
  have every (u v : Fin n) : (u,v) ∈ pairs :=
    List.mem_flatMap.mpr ⟨u,mem u,List.mem_map.mpr ⟨v,mem v,rfl⟩⟩
  have init : Invariant B F B :=
    ⟨sym,loop,fun _ _ h => h,fun _ _ h => Or.inl h,bi,
      fun _ => Or.inr (fun _ _ _ => Iff.rfl)⟩
  obtain ⟨D,inv,_,seen⟩ := process fsym twz pairs B init
  refine ⟨D,inv.sym,inv.loopless,inv.bi,inv.sub,inv.allowed,?_⟩
  intro root
  by_cases good : GoodAt D root
  · exact Or.inl good
  · have orig := (inv.reason root).resolve_left good
    right
    refine ⟨orig,?_⟩
    intro u v path edge
    have active : ∃ z, B u z := by
      apply Classical.byContradiction
      intro no
      have isolated : ∀ z, ¬D u z := fun z h => no ⟨z,(orig u path z).mp h⟩
      have self {y} (py : Reach D u y) : y = u := by
        induction py with
        | refl => rfl
        | step _ ey ih => exact False.elim (isolated _ (ih ▸ ey))
      apply good
      apply good_move path _ inv.sym
      refine ⟨fun _ _ => .one, fun _ _ => rfl,?_⟩
      intro y z py yz
      exact False.elim (isolated z (self py ▸ yz))
    exact path.trans (seen _ _ (every _ _) ⟨edge,Or.inl active⟩)

/-- A local repair can change edges only within its original component. Its
correctness condition uses the incident sums of its own repaired relation. -/
structure ComponentPlan {n} (D F : Rel n) (root : Fin n) where
  graph : Rel n
  weights : Fin n → Fin n → Graph.Weight
  sym : ∀ u v, graph u v → graph v u
  loopless : ∀ u, ¬graph u u
  weightSym : ∀ u v, weights u v = weights v u
  stays : ∀ u v, Reach D root u → graph u v → Reach D root v
  preserves : ∀ u v, Reach D root u → D u v → graph u v
  allowed : ∀ u v, Reach D root u → graph u v → D u v ∨ F u v
  correct : ∀ u v, Reach D root u → graph u v →
    localSum graph weights u ≠ localSum graph weights v

private noncomputable def choosePoint {n} (p : Fin n → Prop) (h : ∃ z, p z) := Classical.choose h

private theorem choosePoint_eq {n} {p q : Fin n → Prop} (hp : ∃ z, p z) (hq : ∃ z, q z)
    (heq : ∀ z, p z ↔ q z) : choosePoint p hp = choosePoint q hq := by
  have e : p = q := funext (fun z => propext (heq z))
  subst q
  rfl

/-- Glue component repairs using one representative per D-component. Correctness
of the resulting weights is tested at every edge of the single combined graph. -/
theorem assemble {n} {D F : Rel n} (symD : ∀ u v, D u v → D v u)
    (each : ∀ u, Nonempty (ComponentPlan D F u)) :
    ∃ (E : Rel n) (w : Fin n → Fin n → Graph.Weight),
      (∀ u v, E u v → E v u) ∧ (∀ u, ¬ E u u) ∧ (∀ u v, w u v = w v u) ∧
      (∀ u v, D u v → E u v) ∧ (∀ u v, E u v → D u v ∨ F u v) ∧
      ∀ u v, E u v → localSum E w u ≠ localSum E w v := by
  classical
  let rep := fun v => choosePoint (Reach D v) ⟨v, .refl _⟩
  have here (v) : Reach D (rep v) v :=
    (show Reach D v (rep v) from Classical.choose_spec (show ∃ w, Reach D v w from ⟨v,.refl _⟩)).flip symD
  have same {u v} (p : Reach D u v) : rep u = rep v := choosePoint_eq _ _ (fun _ =>
    ⟨fun h => (p.flip symD).trans h, fun h => p.trans h⟩)
  let P := fun z => Classical.choice (each z)
  let E := fun u v => (P (rep u)).graph u v
  have near {u v} (h : E u v) : Reach D u v :=
    ((here u).flip symD).trans ((P (rep u)).stays u v (here u) h)
  let w := fun u v => if Reach D u v then (P (rep u)).weights u v else Graph.Weight.one
  have sums (v) : localSum E w v = localSum (P (rep v)).graph (P (rep v)).weights v := by
    unfold localSum
    congr 2
    funext j
    by_cases e : E v j
    · simp [E] at e
      simp [E,e,w,near e]
    · have ne : ¬ (P (rep v)).graph v j := e
      simp [E,ne]
  refine ⟨E,w,?_,fun u => (P (rep u)).loopless u,?_,?_,?_,?_⟩
  · intro u v h
    change (P (rep v)).graph v u
    rw [← same (near h)]
    exact (P (rep u)).sym u v h
  · intro u v
    by_cases h : Reach D u v
    · simp only [w,if_pos h,if_pos (h.flip symD)]
      rw [← same h]
      exact (P (rep u)).weightSym u v
    · have no : ¬Reach D v u := fun h' => h (h'.flip symD)
      simp [w,h,no]
  · exact fun u v e => (P (rep u)).preserves u v (here u) e
  · exact fun u v e => (P (rep u)).allowed u v (here u) e
  · intro u v e
    rw [sums u,sums v,← same (near e)]
    exact (P (rep u)).correct u v (here u) e

/-- The remaining external interface is local: a *closed bad initial component*
has a repair using permitted edges inside it. The theorem derives a global D
and one weighting, and does not take a global repair as a hypothesis. -/
theorem blueRepair_of_closed {n} (B F : Rel n) (sym : ∀ u v, B u v → B v u)
    (loop : ∀ u, ¬B u u) (bi : Bipartite B) (fsym : ∀ u v, F u v → F v u)
    (twz : BridgeCriterion n)
    (closedBad : ∀ u, Closed F B u → ¬ GoodAt B u → Nonempty (ComponentPlan B F u)) :
    ∃ (E : Rel n) (w : Fin n → Fin n → Graph.Weight),
      (∀ u v, E u v → E v u) ∧ (∀ u, ¬E u u) ∧ (∀ u v, w u v = w v u) ∧
      (∀ u v, B u v → E u v) ∧ (∀ u v, E u v → B u v ∨ F u v) ∧
      ∀ u v, E u v → localSum E w u ≠ localSum E w v := by
  classical
  obtain ⟨D,ds,dl,_,sub,limit,classify⟩ := glueBlueComponents B F sym loop bi fsym twz
  have pieces (u) : Nonempty (ComponentPlan D F u) := by
    by_cases good : GoodAt D u
    · obtain ⟨w,ws,ok⟩ := good
      exact ⟨⟨D,w,ds,dl,ws,fun _ _ p e => .step p e,fun _ _ _ e => e, fun _ _ _ e => Or.inl e,ok⟩⟩
    · obtain ⟨orig,cl⟩ := (classify u).resolve_left good
      have paths := original_reach_iff sub orig
      have clB : Closed F B u := fun a b p e => (paths b).mp (cl a b ((paths a).mpr p) e)
      have badB : ¬GoodAt B u := by
        rintro ⟨w,ws,ok⟩
        apply good
        refine ⟨w,ws,?_⟩
        intro v z path edge
        rw [sum_eq_on_row w v (orig v path),sum_eq_on_row w z (orig z (.step path edge))]
        exact ok _ _ ((paths _).mp path) ((orig _ path _).mp edge)
      obtain ⟨p⟩ := closedBad u clB badB
      refine ⟨⟨p.graph,p.weights,p.sym,p.loopless,p.weightSym,?_,?_,?_,?_⟩⟩
      · exact fun a b pp e => (paths b).mpr (p.stays _ _ ((paths a).mp pp) e)
      · exact fun a b pp e => p.preserves _ _ ((paths a).mp pp) ((orig _ pp _).mp e)
      · intro a b pp e
        exact (p.allowed _ _ ((paths a).mp pp) e).imp (sub _ _) id
      · exact fun a b pp e => p.correct _ _ ((paths a).mp pp) e
  obtain ⟨E,w,es,el,ws,dE,cap,ok⟩ := assemble ds pieces
  exact ⟨E,w,es,el,ws,fun a b e => dE _ _ (sub _ _ e),
    fun a b e => (cap _ _ e).elim (limit a b) Or.inr,ok⟩

end Formal22.BlueComponents
