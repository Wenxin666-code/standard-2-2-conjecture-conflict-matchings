import Formal22.RedMatching
import Formal22.TreeDefs

/-! Encoding a finite simple tree by branching from an arbitrary root.
A graph is a tree precisely when there is a unique reduced (non-backtracking)
walk between every pair of vertices. All vertices and edges below belong to the
original symmetric adjacency matrix. -/

namespace Formal22.TreeGraph

open Formal22

structure Rooting {n : Nat} (G : Graph.Simple n) where
  root : Fin n
  parent : Fin n → Fin n
  depth : Fin n → Nat
  parent_root : parent root = root
  step : ∀ v, v ≠ root → depth (parent v) + 1 = depth v
  adj_iff : ∀ u v, G.adj u v = true ↔
    (u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u)

variable {n : Nat} {G : Graph.Simple n}

inductive Walk (G : Graph.Simple n) (r : Fin n) : Fin n → Type where
  | nil : Walk G r r
  | step {u : Fin n} (w : Walk G r u) (v : Fin n) (edge : G.adj u v = true) : Walk G r v

namespace Walk

def previous {r v : Fin n} : Walk G r v → Option (Fin n)
  | .nil => none
  | .step (u := u) _ _ _ => some u

def length {r v : Fin n} : Walk G r v → Nat
  | .nil => 0
  | .step w _ _ => length w + 1

inductive Reduced {r : Fin n} : {v : Fin n} → Walk G r v → Prop where
  | nil : Reduced (.nil : Walk G r r)
  | step {u v : Fin n} {w : Walk G r u} {e : G.adj u v = true}
      (reduced : Reduced w) (noReturn : w.previous ≠ some v) : Reduced (.step w v e)

end Walk

/-- Existence and uniqueness of every reduced walk from the indicated root. -/
def UniqueRoutes (G : Graph.Simple n) (r : Fin n) : Prop :=
  ∀ v, ∃ w : Walk G r v, w.Reduced ∧ ∀ q : Walk G r v, q.Reduced → q = w

/-- A nonempty finite graph with a unique reduced walk between each pair of vertices. -/
def IsTree (G : Graph.Simple n) : Prop := 0 < n ∧ ∀ r, UniqueRoutes G r

private noncomputable def route {r : Fin n} (h : UniqueRoutes G r) (v : Fin n) : Walk G r v :=
  Classical.choose (h v)

private theorem routeRed {r : Fin n} (h : UniqueRoutes G r) (v : Fin n) :
    (route h v).Reduced := (Classical.choose_spec (h v)).1

private theorem routeEq {r v : Fin n} (h : UniqueRoutes G r) (q : Walk G r v) (hq : q.Reduced) :
    q = route h v := (Classical.choose_spec (h v)).2 q hq

private theorem route_root {r : Fin n} (h : UniqueRoutes G r) :
    route h r = .nil := (routeEq h .nil .nil).symm

private theorem previous_step {r v : Fin n} (h : UniqueRoutes G r)
    {w : Walk G r v} (hw : w.Reduced) (hne : v ≠ r) :
    ∃ u, w.previous = some u ∧ (route h u).length + 1 = w.length ∧ G.adj u v = true := by
  cases hw with
  | nil => exact False.elim (hne rfl)
  | @step u v q e red _ =>
    exact ⟨u,rfl,by rw [← routeEq h q red]; rfl,e⟩

/-- Root the original graph using genuine adjacency, with no supplied parent map. -/
noncomputable def rootingOfUnique {r : Fin n} (h : UniqueRoutes G r) : Rooting G := by
  let parent := fun v => (route h v).previous.getD r
  refine ⟨r,parent,fun v => (route h v).length,?_,?_,?_⟩
  · simp [parent,route_root,Walk.previous]
  · intro v hv
    obtain ⟨u,hu,hd,_⟩ := previous_step h (routeRed h v) hv
    change (route h ((route h v).previous.getD r)).length + 1 = _
    rw [hu]
    exact hd
  · intro u v
    constructor
    · intro edge
      by_cases back : (route h u).previous = some v
      · have ne : u ≠ r := by
          intro eq
          subst u
          simp [route_root,Walk.previous] at back
        exact Or.inl ⟨ne,by simp [parent,back]⟩
      · have red : (Walk.step (route h u) v edge).Reduced := .step (routeRed h u) back
        have eq := (routeEq h _ red).symm
        have ne : v ≠ r := by
          intro vr
          subst v
          rw [route_root] at eq
          cases eq
        exact Or.inr ⟨ne, by simp [parent,eq,Walk.previous]⟩
    · rintro (⟨un,uv⟩ | ⟨vn,vu⟩)
      · obtain ⟨a,ha,_,he⟩ := previous_step h (routeRed h u) un
        have av : a = v := by simpa [parent,ha] using uv
        simpa [av,G.symm u v] using he
      · obtain ⟨a,ha,_,he⟩ := previous_step h (routeRed h v) vn
        have au : a = u := by simpa [parent,ha] using vu
        simpa [au] using he

namespace Rooting

def kids (R : Rooting G) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun u => decide (u ≠ R.root ∧ R.parent u = v))

@[simp] theorem mem_kids (R : Rooting G) (u v : Fin n) :
    u ∈ R.kids v ↔ u ≠ R.root ∧ R.parent u = v := by
  have hu : u ∈ List.finRange n := List.mem_ofFn.mpr ⟨u,rfl⟩
  simp [kids,hu]

theorem child_spec (R : Rooting G) (v : Fin n) (i : Fin (R.kids v).length) :
    (R.kids v).get i ≠ R.root ∧ R.parent ((R.kids v).get i) = v :=
  (R.mem_kids _ _).mp (List.get_mem _ _)

noncomputable def indexInParent (R : Rooting G) (v : Fin n) (hv : v ≠ R.root) :
    Fin (R.kids (R.parent v)).length :=
  Classical.choose (List.get_of_mem ((R.mem_kids v (R.parent v)).mpr ⟨hv,rfl⟩))

theorem get_indexInParent (R : Rooting G) (v : Fin n) (hv : v ≠ R.root) :
    (R.kids (R.parent v)).get (R.indexInParent v hv) = v :=
  Classical.choose_spec (List.get_of_mem ((R.mem_kids v (R.parent v)).mpr ⟨hv,rfl⟩))

theorem kid_index_unique (R : Rooting G) (v : Fin n) {i j : Fin (R.kids v).length}
    (h : (R.kids v).get i = (R.kids v).get j) : i = j := by
  have a : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    simp only [List.finRange,List.getElem_ofFn]
    intro eq
    have same := congrArg Fin.val eq
    change i = j at same
    omega
  have b : (R.kids v).Nodup := a.filter _
  have neq (i j : Fin (R.kids v).length) (ij : i.val < j.val) :
      (R.kids v).get i ≠ (R.kids v).get j :=
    List.pairwise_iff_getElem.mp b i.val j.val i.isLt j.isLt ij
  apply Fin.ext
  by_cases ij : i.val < j.val
  · exact (neq i j ij h).elim
  · by_cases ji : j.val < i.val
    · exact (neq j i ji h.symm).elim
    · omega

private theorem mem_le_sum (xs : List Nat) {a : Nat} (ha : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with eq | mem
    · simp [eq]
    · have hh := ih mem
      simp only [List.sum_cons]
      omega

private theorem belowMax (R : Rooting G) (v : Fin n) : R.depth v ≤ (List.ofFn R.depth).sum :=
  mem_le_sum _ (List.mem_ofFn.mpr ⟨v,rfl⟩)

/-- Recursing on height terminates because the graph is finite and child depth increases. -/
def encode (R : Rooting G) (p : Fin n → Nat) (v : Fin n) : Rooted.Tree :=
  .node (p v) (R.kids v).length (fun i => encode R p ((R.kids v).get i))
termination_by (List.ofFn R.depth).sum - R.depth v
decreasing_by
  obtain ⟨hn,hp⟩ := R.child_spec v i
  have dec := R.step ((R.kids v).get i) hn
  rw [hp] at dec
  have bound := R.belowMax ((R.kids v).get i)
  omega

theorem encode_eq (R : Rooting G) (p : Fin n → Nat) (v : Fin n) :
    R.encode p v = Rooted.Tree.node (p v) (R.kids v).length
      (fun i => R.encode p ((R.kids v).get i)) := by
  rw [encode]

@[simp] theorem arity_encode (R : Rooting G) (p : Fin n → Nat) (v : Fin n) :
    (R.encode p v).arity = (R.kids v).length := by
  rw [encode_eq]
  rfl

/-- If the root has only the child c, and c has no children, these are all vertices. -/
private theorem tiny (R : Rooting G) (c : Fin n)
    (rootKids : ∀ v, v ∈ R.kids R.root → v = c) (noKids : R.kids c = []) (v : Fin n) :
    v = R.root ∨ v = c := by
  by_cases eq : v = R.root
  · exact Or.inl eq
  · have h := R.step v eq
    have mem : v ∈ R.kids (R.parent v) := (R.mem_kids _ _).mpr ⟨eq,rfl⟩
    rcases tiny R c rootKids noKids (R.parent v) with pr | pc
    · exact Or.inr (rootKids v (pr ▸ mem))
    · rw [pc,noKids] at mem
      simp at mem
termination_by R.depth v

theorem encode_not_singleEdge (R : Rooting G) (p : Fin n → Nat) (hn : 3 ≤ n) :
    ¬ (R.encode p R.root).singleEdge := by
  rw [encode_eq]
  change ¬ ((R.kids R.root).length = 1 ∧ _)
  rintro ⟨one,leaves⟩
  let idx : Fin (R.kids R.root).length := ⟨0,by omega⟩
  let c := (R.kids R.root).get idx
  have noKids : R.kids c = [] := List.length_eq_zero_iff.mp (by
    simpa [c] using leaves idx)
  have rootKids (v : Fin n) (mem : v ∈ R.kids R.root) : v = c := by
    obtain ⟨j,hj⟩ := List.get_of_mem mem
    have he : j = idx := Fin.ext (by have := j.isLt; dsimp [idx]; omega)
    simpa [c,he] using hj.symm
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let d : Fin n := ⟨2,by omega⟩
  have ha := tiny R c rootKids noKids a
  have hb := tiny R c rootKids noKids b
  have hd := tiny R c rootKids noKids d
  have val (v : Fin n) (h : v = R.root ∨ v = c) : v.val = R.root.val ∨ v.val = c.val :=
    h.imp (congrArg Fin.val) (congrArg Fin.val)
  have va := val a ha
  have vb := val b hb
  have vd := val d hd
  dsimp [a,b,d] at va vb vd
  omega


private theorem reversed_parents (R : Rooting G) {u v : Fin n}
    (hu : u ≠ R.root ∧ R.parent u = v) (hv : v ≠ R.root ∧ R.parent v = u) : False := by
  have a := R.step u hu.1
  have b := R.step v hv.1
  rw [hu.2] at a
  rw [hv.2] at b
  omega

/-- The weight on a graph edge is the incoming weight at its deeper endpoint. -/
def edgeWeight (R : Rooting G) (incoming : Fin n → Nat) (u v : Fin n) : Nat :=
  if u ≠ R.root ∧ R.parent u = v then incoming u
  else if v ≠ R.root ∧ R.parent v = u then incoming v else 1

theorem edgeWeight_symm (R : Rooting G) (incoming : Fin n → Nat) (u v : Fin n) :
    R.edgeWeight incoming u v = R.edgeWeight incoming v u := by
  unfold edgeWeight
  by_cases a : u ≠ R.root ∧ R.parent u = v
  · have b : ¬ (v ≠ R.root ∧ R.parent v = u) := R.reversed_parents a
    rw [if_pos a,if_neg b,if_pos a]
  · simp [a]

theorem edgeWeight_child (R : Rooting G) (incoming : Fin n → Nat) (v : Fin n)
    (i : Fin (R.kids v).length) :
    R.edgeWeight incoming v ((R.kids v).get i) = incoming ((R.kids v).get i) := by
  rw [R.edgeWeight_symm]
  unfold edgeWeight
  rw [if_pos (R.child_spec v i)]

private theorem ofFn_map (xs : List α) (f : α → β) :
    List.ofFn (fun i : Fin xs.length => f (xs.get i)) = xs.map f := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.get_eq_getElem]

private theorem ofFn_finRange (f : Fin n → Nat) :
    List.ofFn f = (List.finRange n).map f := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.finRange]

private theorem sumFiltered (xs : List α) (test : α → Bool) (f : α → Nat) :
    (xs.map (fun x => if test x then f x else 0)).sum = ((xs.filter test).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : test x <;> simp [hx,ih]

private theorem sumPlus (f g : Fin n → Nat) :
    (List.ofFn (fun x => f x + g x)).sum =
      (List.ofFn f).sum + (List.ofFn g).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun i => f i.succ) (fun i => g i.succ)
    simp only [List.ofFn_succ,List.sum_cons]
    omega

private theorem sumZeros (n : Nat) : (List.ofFn (n := n) (fun _ => 0)).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ,ih]

private theorem sumAtom (t : Fin n) (z : Nat) :
    (List.ofFn (fun i => if i = t then z else 0)).sum = z := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    refine Fin.cases ?_ (fun t' => ?_) t
    · simp [List.ofFn_succ,Fin.succ_ne_zero,sumZeros]
    · simp [List.ofFn_succ,(Fin.succ_ne_zero t').symm,Fin.succ_inj,ih]

theorem neighborSum_eq (R : Rooting G) (incoming : Fin n → Nat) (v : Fin n) :
    (List.ofFn (fun u => if G.adj v u then R.edgeWeight incoming v u else 0)).sum =
      (if v = R.root then 0 else incoming v) +
      (List.ofFn (fun i : Fin (R.kids v).length => incoming ((R.kids v).get i))).sum := by
  let a := fun u => if v ≠ R.root ∧ R.parent v = u then incoming v else 0
  let b := fun u => if u ≠ R.root ∧ R.parent u = v then incoming u else 0
  have splitSum (u : Fin n) : (if G.adj v u then R.edgeWeight incoming v u else 0) =
      a u + b u := by
    by_cases pa : v ≠ R.root ∧ R.parent v = u
    · have pb : ¬ (u ≠ R.root ∧ R.parent u = v) := R.reversed_parents pa
      have he := (R.adj_iff v u).mpr (Or.inl pa)
      simp only [a,b,he,edgeWeight,if_pos pa,if_neg pb,ite_true,Nat.add_zero]
    · by_cases pb : u ≠ R.root ∧ R.parent u = v
      · have he := (R.adj_iff v u).mpr (Or.inr pb)
        simp [a,b,he,edgeWeight,pa,pb]
      · have he : ¬ G.adj v u = true := fun h => ((R.adj_iff v u).mp h).elim pa pb
        simp [a,b,he,pa,pb]
  have top : (List.ofFn a).sum = if v = R.root then 0 else incoming v := by
    by_cases root : v = R.root
    · simp [a,root,sumZeros]
    · simpa [a,root,eq_comm] using sumAtom (R.parent v) (incoming v)
  have bot : (List.ofFn b).sum =
      (List.ofFn (fun i : Fin (R.kids v).length => incoming ((R.kids v).get i))).sum := by
    rw [ofFn_finRange b, ofFn_map (R.kids v)]
    simpa [kids,b] using sumFiltered (List.finRange n)
      (fun u => decide (u ≠ R.root ∧ R.parent u = v)) incoming
  rw [show (fun u => if G.adj v u then R.edgeWeight incoming v u else 0) =
      (fun u => a u + b u) from funext splitSum, sumPlus,top,bot]

end Rooting

end Formal22.TreeGraph
