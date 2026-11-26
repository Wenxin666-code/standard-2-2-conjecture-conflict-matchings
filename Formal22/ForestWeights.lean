import Formal22.TreeWeights
import Formal22.Components

/-! Componentwise gluing on the original finite graph. -/
namespace Formal22.ForestWeights

open Formal22
open Formal22.TreeGraph.Rooting (weightedDegree)
variable {n : Nat}

def IsolatedUnloaded (G : Graph.Simple n) (p : Fin n → Nat) (u v : Fin n) : Prop :=
  p u = 0 ∧ p v = 0 ∧ (∀ z, G.adj u z = true → z = v) ∧ (∀ z, G.adj v z = true → z = u)

/-- One weighting on S with explicitly prescribed permitted conflict edges. -/
def AdmissibleOn (G : Graph.Simple n) (p : Fin n → Nat) (S : Fin n → Prop)
    (exception : Fin n → Fin n → Prop) : Prop :=
  ∃ w : Fin n → Fin n → Nat, (∀ u v, w u v = w v u) ∧
    ∀ u v, S u → G.adj u v = true → Rooted.Weight (w u v) ∧
      (p u + weightedDegree G w u = p v + weightedDegree G w v → exception u v)

/-- Take one witness on each component. Its contributions at every neighbor
occur in the original incidence sum with their original weights. -/
theorem glue (G : Graph.Simple n) (p : Fin n → Nat) (C : Fin n → Fin n → Prop)
    (e : Fin n → Fin n → Prop) (self : ∀ u, C u u)
    (same : ∀ u v, G.adj u v = true → C u = C v)
    (witness : ∀ u, AdmissibleOn G p (C u) e) :
    AdmissibleOn G p (fun _ => True) e := by
  classical
  let pick := fun S : Fin n → Prop => if ok : AdmissibleOn G p S e then Classical.choose ok else fun _ _ => 1
  have spec (v : Fin n) := Classical.choose_spec (witness v)
  have valid (v : Fin n) : (∀ u j, pick (C v) u j = pick (C v) j u) ∧
      ∀ u j, C v u → G.adj u j = true → Rooted.Weight (pick (C v) u j) ∧
        (p u + weightedDegree G (pick (C v)) u = p j + weightedDegree G (pick (C v)) j → e u j) := by
    simpa [pick,witness v] using spec v
  let w := fun u v => if G.adj u v then pick (C u) u v else 1
  have total (v : Fin n) : weightedDegree G w v = weightedDegree G (pick (C v)) v := by
    unfold weightedDegree
    apply congrArg (fun f : Fin n → Nat => (List.ofFn f).sum)
    funext z
    cases hz : G.adj v z <;> simp [w,hz]
  refine ⟨w,?_,?_⟩
  · intro u v
    cases he : G.adj u v with
    | false => simp [w, he, ← G.symm u v]
    | true =>
      have sc := same u v he
      simp [w,he,← G.symm u v,sc,(valid v).1 u v]
  · intro u v _ edge
    obtain ⟨weight,ex⟩ := (valid u).2 u v (self u) edge
    refine ⟨by simpa [w,edge] using weight,?_⟩
    intro eq
    apply ex
    simpa [total, same u v edge] using eq

private theorem sumUnit {m : Nat} (y : Fin m) :
    (List.ofFn (fun z : Fin m => if z = y then 1 else 0)).sum = 1 := by
  induction m with
  | zero => exact Fin.elim0 y
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) y
    · have zeros (k : Nat) : (List.ofFn (n := k) fun _ => 0).sum = 0 := by
        induction k with
        | zero => rfl
        | succ k ih => simp [List.ofFn_succ,ih]
      simp [List.ofFn_succ,Fin.succ_ne_zero,zeros]
    · simp [List.ofFn_succ,(Fin.succ_ne_zero i).symm,Fin.succ_inj,ih]

theorem weightSmall (G : Graph.Simple n) (small : n ≤ 2)
    (p : Fin n → Nat) (side : Fin n → Bool)
    (flip : ∀ u v, G.adj u v = true → side v = !(side u))
    (off : ∀ v, side v = false → p v = 0) :
    AdmissibleOn G p (fun _ => True) (IsolatedUnloaded G p) := by
  let w : Fin n → Fin n → Nat := fun _ _ => 1
  refine ⟨w,fun _ _ => rfl, ?_⟩
  intro u v _ edge
  refine ⟨Or.inl rfl, ?_⟩
  have ne : u ≠ v := by intro eq; subst v; simp [G.loopless] at edge
  have uv : u.val ≠ v.val := fun h => ne (Fin.ext h)
  have all (z : Fin n) : z = u ∨ z = v := by
    have hu := u.isLt
    have hv := v.isLt
    have hz := z.isLt
    rcases (show z.val = u.val ∨ z.val = v.val by omega) with h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have single (x y : Fin n) (ex : G.adj x y = true) (enum : ∀ z : Fin n, z = x ∨ z = y) :
      ∀ z, G.adj x z = true → z = y := by
    intro z ez
    rcases enum z with rfl | done
    · simp [G.loopless] at ez
    · exact done
  have us := single u v edge all
  have vs := single v u ((G.symm v u).trans edge) (fun z => (all z).symm)
  have deg (x y : Fin n) (ex : G.adj x y = true) (uniq : ∀ z, G.adj x z = true → z = y) :
      weightedDegree G w x = 1 := by
    unfold weightedDegree
    have terms : (fun z => if G.adj x z then w x z else 0) =
        (fun z => if z = y then 1 else 0) := by
      funext z
      by_cases eq : z = y
      · subst z; simp [ex,w]
      · have he : G.adj x z = false := by cases hz : G.adj x z <;> simp_all
        simp [he,eq]
    rw [terms]
    exact sumUnit y
  have du := deg u v edge us
  have dv := deg v u ((G.symm v u).trans edge) vs
  intro equal
  have eqp : p u = p v := by omega
  have opposed := flip u v edge
  have zero : p u = 0 := by
    cases ea : side u with
    | false => exact off u ea
    | true =>
      have eb : side v = false := by simpa [ea] using opposed
      exact eqp.trans (off v eb)
  exact ⟨zero,eqp.symm.trans zero,us,vs⟩

theorem weightTree (G : Graph.Simple n) (tree : TreeGraph.IsTree G)
    (p : Fin n → Nat) (side : Fin n → Bool)
    (flip : ∀ u v, G.adj u v = true → side v = !(side u))
    (off : ∀ v, side v = false → p v = 0) :
    AdmissibleOn G p (fun _ => True) (IsolatedUnloaded G p) := by
  by_cases big : 3 ≤ n
  · obtain ⟨w,hs,hw,good⟩ := TreeGraph.oneShoreTree tree big side p flip off
    exact ⟨w,hs,fun u v _ edge => ⟨hw u v edge, fun eq => False.elim (good u v edge eq)⟩⟩
  · exact weightSmall G (by omega) p side flip off

open Formal22.Component

private theorem weightPart (G : Graph.Simple n) (S : Fin n → Prop)
    (closed : ∀ v u, S v → G.adj v u = true → S u)
    (tree : TreeGraph.IsTree (induced G S)) (p : Fin n → Nat) (side : Fin n → Bool)
    (flip : ∀ u v, G.adj u v = true → side v = !(side u))
    (off : ∀ v, side v = false → p v = 0) :
    AdmissibleOn G p S (IsolatedUnloaded G p) := by
  classical
  let H := induced G S
  let load := fun i => p (emb S i)
  let shore := fun i => side (emb S i)
  obtain ⟨w,ws,good⟩ := weightTree H tree load shore
    (fun i j he => flip _ _ he) (fun i hi => off _ hi)
  let lifted := fun u v => if hu : S u then if hv : S v then
      w (index S u hu) (index S v hv) else 1 else 1
  have ev (i j : Fin (verts S).length) : lifted (emb S i) (emb S j) = w i j := by
    simp [lifted,emb_mem S,index_emb]
  have sums (i : Fin (verts S).length) : weightedDegree G lifted (emb S i) =
      weightedDegree H w i := by
    exact (sum_on_closed G S closed lifted i).trans (by simp only [weightedDegree,H,ev])
  have good' (i j : Fin (verts S).length) (he : H.adj i j = true) :
      Rooted.Weight (lifted (emb S i) (emb S j)) ∧
      (p (emb S i) + weightedDegree G lifted (emb S i) =
       p (emb S j) + weightedDegree G lifted (emb S j) →
       IsolatedUnloaded G p (emb S i) (emb S j)) := by
    obtain ⟨hw,exception⟩ := good i j trivial he
    refine ⟨by simpa [ev] using hw, ?_⟩
    intro eq
    obtain ⟨pi,pj,ui,uj⟩ := exception (by simpa [sums,load] using eq)
    refine ⟨pi,pj,?_,?_⟩
    · intro z ez
      have sz := closed _ _ (emb_mem S i) ez
      let k := index S z sz
      have keyed : emb S k = z := emb_index S z sz
      have he' : H.adj i k = true := by change G.adj (emb S i) (emb S k) = true; simpa [keyed] using ez
      exact keyed.symm.trans (congrArg (emb S) (ui k he'))
    · intro z ez
      have sz := closed _ _ (emb_mem S j) ez
      let k := index S z sz
      have keyed : emb S k = z := emb_index S z sz
      have he' : H.adj j k = true := by change G.adj (emb S j) (emb S k) = true; simpa [keyed] using ez
      exact keyed.symm.trans (congrArg (emb S) (uj k he'))
  refine ⟨lifted,?_,?_⟩
  · intro u v; by_cases su : S u <;> by_cases sv : S v <;> simp [lifted,su,sv,ws]
  · intro u v su he
    have sv := closed _ _ su he
    let i := index S u su
    let j := index S v sv
    have eu : emb S i = u := emb_index S u su
    have ev' : emb S j = v := emb_index S v sv
    have edge : H.adj i j = true := by change G.adj (emb S i) (emb S j) = true; simpa [eu,ev'] using he
    simpa [eu,ev'] using good' i j edge

/-- Each component is a tree, isolated vertices included. A red conflict can
survive only on an entire isolated edge whose endpoint offsets both vanish. -/
theorem weightComponents (G : Graph.Simple n)
    (trees : ∀ r, TreeGraph.IsTree (induced G (Reach G r)))
    (p : Fin n → Nat) (side : Fin n → Bool)
    (flip : ∀ u v, G.adj u v = true → side v = !(side u))
    (off : ∀ v, side v = false → p v = 0) :
    AdmissibleOn G p (fun _ => True) (IsolatedUnloaded G p) := by
  let C := Reach G
  apply glue G p C _ (reach_refl G)
  · intro u v he
    have reached : Reach G u v := ⟨.step .nil v he⟩
    funext z
    exact propext ⟨reach_trans G (reach_symm G reached),reach_trans G reached⟩
  · exact fun u => weightPart G _ (reach_closed G u) (trees u) p side flip off

/-- Same theorem for the no-two-core definition used by the forest selection. -/
theorem oneShoreForest (G : Graph.Simple n)
    (acyclic : ForestChoice.Forest (fun u v => G.adj u v = true))
    (p : Fin n → Nat) (side : Fin n → Bool)
    (flip : ∀ u v, G.adj u v = true → side v = !(side u))
    (off : ∀ v, side v = false → p v = 0) :
    AdmissibleOn G p (fun _ => True) (IsolatedUnloaded G p) :=
  weightComponents G (fun r => component_tree G r acyclic) p side flip off

end Formal22.ForestWeights
