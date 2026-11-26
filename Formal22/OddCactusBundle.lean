import Formal22.OddCactusSubdivision

namespace Formal22.OddCactus.Subdivision

def Joined (es : List (Edge V)) (x y : V) : Prop := ∃ w, (x,y,w) ∈ es ∨ (y,x,w) ∈ es

private theorem Joined.symm {es : List (Edge V)} {x y : V} (h : Joined es x y) : Joined es y x := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,hw.symm⟩

def bundle (rest : List (Edge V)) (x y : V) (ws : List Nat) : List (Edge V) :=
  (ws.map (fun w => (x,y,w))) ++ rest

@[simp] theorem total_bundle [DecidableEq V] (rest : List (Edge V)) (x y v : V) (ws : List Nat) :
    total (bundle rest x y ws) v = (if x=v ∨ y=v then ws.sum else 0) + total rest v := by
  induction ws with
  | nil => simp [bundle]
  | cons w ws ih =>
    change total ((x,y,w) :: bundle rest x y ws) v = _
    rw [total_cons,ih]
    by_cases hit : x=v ∨ y=v <;> simp [hit,Nat.add_assoc]

private theorem sum_join (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

private theorem choose_bundle (q a b c d : Nat) (hq : 2 ≤ q) :
    ∃ ws : List Nat, ws.length = q ∧ (∀ w ∈ ws, w = 1 ∨ w = 2) ∧
      ws.sum+a ≠ c ∧ ws.sum+b ≠ d := by
  have sel : ∃ j : Nat, j ≤ 2 ∧ q+j+a ≠ c ∧ q+j+b ≠ d := by
    by_cases h₀ : q+a ≠ c ∧ q+b ≠ d
    · exact ⟨0,by omega⟩
    by_cases h₁ : q+1+a ≠ c ∧ q+1+b ≠ d
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  obtain ⟨j,hj,hc,hd⟩ := sel
  let ws := List.replicate (q-j) 1 ++ List.replicate j 2
  have sm : ws.sum = q+j := by simp [ws,sum_join]; omega
  refine ⟨ws,by simp [ws]; omega,?_,by rwa [sm],by rwa [sm]⟩
  intro w hw
  simp [ws] at hw
  rcases hw with ⟨_,h⟩ | ⟨_,h⟩ <;> simp_all

/-- Weighting-extension half of TWZ 5.1, reduction (6). A distinguished edge
is replaced by any number q ≥ 2 of parallel edges. The other neighbours of
each end may even be several vertices, provided their external sums coincide. -/
theorem thicken_proper [DecidableEq V] (rest : List (Edge V)) (x y : V) (s q a b : Nat)
    (proper : Proper ((x,y,s) :: rest)) (hq : 2 ≤ q)
    (atX : ∀ v, v ≠ x → v ≠ y → Joined rest x v → total rest v = a)
    (atY : ∀ v, v ≠ x → v ≠ y → Joined rest y v → total rest v = b) :
    ∃ ws : List Nat, ws.length = q ∧ Proper (bundle rest x y ws) := by
  obtain ⟨_,different⟩ := proper (x,y,s) (by simp)
  change total ((x,y,s)::rest) x ≠ total ((x,y,s)::rest) y at different
  have xy : x ≠ y := by intro h; subst y; exact different rfl
  have distinct : total rest x ≠ total rest y := by simpa using different
  obtain ⟨ws,count,legal,ha,hb⟩ := choose_bundle q (total rest x) (total rest y) a b hq
  let es := bundle rest x y ws
  have xy' : total es x ≠ total es y := by simpa [es] using distinct
  have one (u v : V) (inside : u=x ∨ u=y) (vx : v ≠ x) (vy : v ≠ y) (adj : Joined rest u v) :
      total es u ≠ total es v := by
    rcases inside with rfl | rfl
    · simpa [es,Ne.symm vx,Ne.symm vy,atX v vx vy adj] using ha
    · simpa [es,Ne.symm vx,Ne.symm vy,atY v vx vy adj] using hb
  refine ⟨ws,count,?_⟩
  rintro ⟨u,v,w⟩ mem
  change (w=1 ∨ w=2) ∧ total es u ≠ total es v
  simp only [bundle,List.mem_append,List.mem_map] at mem
  rcases mem with ⟨w',h,f⟩ | mem
  · cases f
    exact ⟨legal _ h,xy'⟩
  · obtain ⟨l,d⟩ := proper (u,v,w) (List.mem_cons_of_mem _ mem)
    refine ⟨l,?_⟩
    change total ((x,y,s)::rest) u ≠ total ((x,y,s)::rest) v at d
    have uv : u ≠ v := by intro e; subst v; exact d rfl
    have edge : Joined rest u v := ⟨w,Or.inl mem⟩
    by_cases ui : u=x ∨ u=y
    · by_cases vi : v=x ∨ v=y
      · rcases ui with rfl | rfl <;> rcases vi with rfl | rfl
        · exact False.elim (uv rfl)
        · exact xy'
        · exact Ne.symm xy'
        · exact False.elim (uv rfl)
      · exact one u v ui (fun h => vi (.inl h)) (fun h => vi (.inr h)) edge
    · by_cases vi : v=x ∨ v=y
      · exact Ne.symm (one v u vi (fun h => ui (.inl h)) (fun h => ui (.inr h)) edge.symm)
      · have ux : x ≠ u := fun h => ui (.inl h.symm)
        have uy : y ≠ u := fun h => ui (.inr h.symm)
        have vx : x ≠ v := fun h => vi (.inl h.symm)
        have vy : y ≠ v := fun h => vi (.inr h.symm)
        simpa [es,ux,uy,vx,vy] using d

end Formal22.OddCactus.Subdivision
