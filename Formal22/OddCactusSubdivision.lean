import Std

namespace Formal22.OddCactus.Subdivision

/-- A list indexes edge occurrences, so parallel edges are retained. -/
abbrev Edge (V : Type) := V × V × Nat

def total [DecidableEq V] (es : List (Edge V)) (v : V) : Nat :=
  (es.map (fun e => if e.1 = v ∨ e.2.1 = v then e.2.2 else 0)).sum

def Proper [DecidableEq V] (es : List (Edge V)) : Prop :=
  ∀ e ∈ es, (e.2.2 = 1 ∨ e.2.2 = 2) ∧ total es e.1 ≠ total es e.2.1

@[simp] theorem total_cons [DecidableEq V] (e : Edge V) (es : List (Edge V)) (v : V) :
    total (e :: es) v = (if e.1 = v ∨ e.2.1 = v then e.2.2 else 0) + total es v := by
  simp [total]

inductive Vertex (V : Type) where
  | old (v : V)
  | p | q | r | t
  deriving DecidableEq

open Vertex

def lift (e : Edge V) : Edge (Vertex V) := (old e.1, old e.2.1, e.2.2)

@[simp] theorem total_lift_old [DecidableEq V] (es : List (Edge V)) (v : V) :
    total (es.map lift) (old v) = total es v := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [lift,ih]

private theorem total_lift_new [DecidableEq V] (es : List (Edge V)) (u : Vertex V)
    (fresh : ∀ v, old v ≠ u) : total (es.map lift) u = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [lift,fresh,ih]

/-- Replace a single distinguished edge by a path of length five. All other
    edge occurrences are inherited with their original weights. -/
def expand (rest : List (Edge V)) (a b : V) (s h m k : Nat) : List (Edge (Vertex V)) :=
  (old a,p,s) :: (p,q,h) :: (q,r,m) :: (r,t,k) :: (t,old b,s) :: rest.map lift

@[simp] theorem expand_old [DecidableEq V] (rest : List (Edge V)) (a b v : V)
    (distinct : a ≠ b) (s h m k : Nat) :
    total (expand rest a b s h m k) (old v) = total ((a,b,s) :: rest) v := by
  by_cases av : a = v
  · subst v; simp [expand,Ne.symm distinct]
  · by_cases bv : b = v <;> simp [expand,av,bv]

private theorem new_totals [DecidableEq V] (rest : List (Edge V)) (a b : V) (s h m k : Nat) :
    let es := expand rest a b s h m k
    total es p = s + h ∧ total es q = h + m ∧ total es r = m + k ∧ total es t = k + s := by
  have hp := total_lift_new rest (p : Vertex V) (by intro v; simp)
  have hq := total_lift_new rest (q : Vertex V) (by intro v; simp)
  have hr := total_lift_new rest (r : Vertex V) (by intro v; simp)
  have ht := total_lift_new rest (t : Vertex V) (by intro v; simp)
  simp [expand,hp,hq,hr,ht]

private theorem choose_weights (s u v : Nat) (hs : s = 1 ∨ s = 2) (different : u ≠ v) :
    ∃ h m k, ((h=1 ∨ h=2) ∧ (m=1 ∨ m=2) ∧ (k=1 ∨ k=2)) ∧
      u ≠ s+h ∧ s+h ≠ h+m ∧ h+m ≠ m+k ∧ m+k ≠ k+s ∧ k+s ≠ v := by
  by_cases first : u ≠ s+1 ∧ s+2 ≠ v
  · rcases hs with hs | hs
    · exact ⟨1,2,2,by decide,by omega⟩
    · exact ⟨1,1,2,by decide,by omega⟩
  · rcases hs with hs | hs
    · exact ⟨2,2,1,by decide,by omega⟩
    · exact ⟨2,1,1,by decide,by omega⟩

/-- The weighting-extension half of reduction (5) in TWZ Theorem 5.1.
    The selected occurrence may have parallel copies in the remaining graph. -/
theorem lift_proper [DecidableEq V] (rest : List (Edge V)) (a b : V) (s : Nat)
    (proper : Proper ((a,b,s) :: rest)) :
    ∃ h m k, Proper (expand rest a b s h m k) := by
  let cs := (a,b,s) :: rest
  obtain ⟨legal,diff⟩ := proper (a,b,s) (by simp)
  have ab : a ≠ b := by intro eq; subst b; exact diff rfl
  obtain ⟨h,m,k,⟨lh,lm,lk⟩,hu,hp,hq,hr,ht⟩ := choose_weights s (total cs a) (total cs b) legal diff
  obtain ⟨ep,eq,er,et⟩ := new_totals rest a b s h m k
  refine ⟨h,m,k,?_⟩
  intro e he
  simp only [expand,List.mem_cons,List.mem_map] at he
  rcases he with e0 | e1 | e2 | e3 | e4 | ⟨e',mem,rfl⟩
  · subst e; exact ⟨legal,by simpa [expand_old _ _ _ _ ab,ep,cs] using hu⟩
  · subst e; exact ⟨lh,by simpa [ep,eq] using hp⟩
  · subst e; exact ⟨lm,by simpa [eq,er] using hq⟩
  · subst e; exact ⟨lk,by simpa [er,et] using hr⟩
  · subst e; exact ⟨legal,by simpa [expand_old _ _ _ _ ab,et,cs] using ht⟩
  · obtain ⟨l,d⟩ := proper e' (List.mem_cons_of_mem _ mem)
    exact ⟨l,by simpa [lift,expand_old _ _ _ _ ab] using d⟩

end Formal22.OddCactus.Subdivision
