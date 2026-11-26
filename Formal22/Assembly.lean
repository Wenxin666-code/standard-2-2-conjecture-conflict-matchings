import Formal22.HostAssignment
import Formal22.BlueComponents

/-! Construction on the original vertex set. Numerical matrices encode edge
weights with zero for an absent edge. All exported labellings use actual
1,2-valued symmetric weights and the sums in Graph.colourSum. -/
namespace Formal22.Assembly
open Graph
abbrev Rel (n : Nat) := Fin n → Fin n → Prop
abbrev Matrix (n : Nat) := Fin n → Fin n → Nat
abbrev VertexSet (n : Nat) := Fin n → Prop
variable {n : Nat}

def rowSum (a : Matrix n) (v : Fin n) := (List.ofFn (a v)).sum

theorem ofFn_add {k : Nat} (f g : Fin k → Nat) :
    (List.ofFn (fun u => f u + g u)).sum = (List.ofFn f).sum + (List.ofFn g).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.sum_cons]
    rw [ih (fun u => f u.succ) (fun u => g u.succ)]
    omega

theorem sum_zeros (n : Nat) : (List.ofFn (fun _ : Fin n => (0 : Nat))).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.ofFn_succ] using ih

theorem pointSum {k : Nat} (c : Fin k) (a : Nat) :
    (List.ofFn (fun i => if c = i then a else 0)).sum = a := by
  induction k with
  | zero => exact Fin.elim0 c
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) c
    · simp [List.ofFn_succ, (Fin.succ_ne_zero _).symm, sum_zeros]
    · simpa [List.ofFn_succ, Fin.succ_ne_zero] using ih j

theorem sum_ge_entry {k : Nat} (f : Fin k → Nat) (i : Fin k) : f i ≤ (List.ofFn f).sum := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [List.ofFn_succ]
    · have b := ih (fun j => f j.succ) j
      simp only [List.ofFn_succ,List.sum_cons]
      omega

def Legal (a : Nat) := a = 1 ∨ a = 2

private theorem legal_val (w : Weight) : Legal w.val := by cases w <;> simp [Legal, Weight.val]

def toWeight (a : Nat) : Weight := if a = 1 then .one else .two

private theorem toWeight_val {a : Nat} (h : Legal a) : (toWeight a).val = a := by
  rcases h with rfl | rfl <;> decide

def Compatible (G : Simple n) (r b : Matrix n) : Prop :=
  ∀ u v, (G.adj u v = false ∧ r u v = 0 ∧ b u v = 0) ∨
    (G.adj u v = true ∧ Legal (r u v) ∧ b u v = 0) ∨
    (G.adj u v = true ∧ r u v = 0 ∧ Legal (b u v))

/-- Convert two disjoint weight matrices back into a genuine labelling;
the sum and edge relations agree in both directions. -/
theorem pack (G : Simple n) (r b : Matrix n)
    (rs : ∀ u v, r u v = r v u) (bs : ∀ u v, b u v = b v u) (hc : Compatible G r b) :
    ∃ L : Labelling G, (∀ v, colourSum L .red v = rowSum r v) ∧
      (∀ v, colourSum L .blue v = rowSum b v) ∧
      (∀ u v, HasColour L .red u v ↔ 0 < r u v) ∧
      (∀ u v, HasColour L .blue u v ↔ 0 < b u v) := by
  let L : Labelling G := ⟨fun u v => if r u v = 0 then (.blue,toWeight (b u v))
    else (.red,toWeight (r u v)), by intro u v; dsimp only; rw [rs u v,bs u v]⟩
  have qr (u v) : (if G.adj u v && decide ((L.label u v).1 = .red) then
      (L.label u v).2.val else 0) = r u v := by
    rcases hc u v with ⟨no,rr,bb⟩ | ⟨yes,hr,bb⟩ | ⟨yes,rr,hb⟩
    · simp [no,rr]
    · have pos : r u v ≠ 0 := by rcases hr with h|h <;> omega
      simp [L,yes,pos,toWeight_val hr]
    · simp [L,yes,rr]
  have qb (u v) : (if G.adj u v && decide ((L.label u v).1 = .blue) then
      (L.label u v).2.val else 0) = b u v := by
    rcases hc u v with ⟨no,rr,bb⟩ | ⟨yes,hr,bb⟩ | ⟨yes,rr,hb⟩
    · simp [no,bb]
    · have pos : r u v ≠ 0 := by rcases hr with h|h <;> omega
      simp [L,yes,pos,bb]
    · simp [L,yes,rr,toWeight_val hb]
  refine ⟨L, fun v => ?_, fun v => ?_, fun u v => ?_, fun u v => ?_⟩
  · simp only [colourSum,qr,rowSum]
  · simp only [colourSum,qb,rowSum]
  · rcases hc u v with ⟨no,rr,_⟩ | ⟨yes,hr,_⟩ | ⟨yes,rr,_⟩
    · simp [HasColour,no,rr]
    · rcases hr with e|e <;> simp [HasColour,L,yes,e]
    · simp [HasColour,L,yes,rr]
  · rcases hc u v with ⟨no,_,bb⟩ | ⟨yes,hr,bb⟩ | ⟨yes,rr,hb⟩
    · simp [HasColour,no,bb]
    · rcases hr with e|e <;> simp [HasColour,L,yes,e,bb]
    · rcases hb with e|e <;> simp [HasColour,L,yes,e,rr]

noncomputable def spokeWeight (U : VertexSet n) (host : Fin n → Fin n) (a : Fin n → Weight) : Matrix n := by
  classical exact fun v u => if U v ∧ host v = u then (a v).val
    else if U u ∧ host u = v then (a u).val else 0

private theorem spoke_symm (U : VertexSet n) (host : Fin n → Fin n) (a : Fin n → Weight)
    (apart : ∀ u, U u → ¬ U (host u)) (v u : Fin n) :
    spokeWeight U host a v u = spokeWeight U host a u v := by
  classical
  by_cases left : U v ∧ host v = u <;> by_cases right : U u ∧ host u = v
  · exact (apart v left.1 (left.2 ▸ right.1)).elim
  all_goals simp [spokeWeight,left,right]

private theorem spoke_at_client (U : VertexSet n) (host : Fin n → Fin n) (a : Fin n → Weight)
    (apart : ∀ u, U u → ¬ U (host u)) {v : Fin n} (cv : U v) :
    rowSum (spokeWeight U host a) v = (a v).val := by
  classical
  have rr : spokeWeight U host a v = fun u => if host v = u then (a v).val else 0 := by
    funext u
    have no : ¬(U u ∧ host u = v) := fun h => apart u h.1 (h.2 ▸ cv)
    simp [spokeWeight,cv,no]
  simp [rowSum,rr,pointSum]

noncomputable def masked (D : Rel n) (a : Fin n → Fin n → Weight) : Matrix n := by
  classical exact fun x y => if D x y then (a x y).val else 0

theorem masked_sum (D : Rel n) (a : Fin n → Fin n → Weight) (v : Fin n) :
    rowSum (masked D a) v = BlueComponents.localSum D a v := rfl

theorem empty_row (m : Matrix n) (v : Fin n) (z : ∀ u, m v u = 0) : rowSum m v = 0 := by
  have he : m v = fun _ => 0 := funext z
  simpa [rowSum,he] using sum_zeros n

/-- Red synthesis after the forest is weighted. Vertices in U have their original
total weights restored by a unique spoke. On host vertices the load is exactly
the sum of all incoming spokes. -/
theorem finish {G : Simple n} (U : VertexSet n) (host : Fin n → Fin n)
    (I D B : Rel n) (wi wd wb : Fin n → Fin n → Weight) (a : Fin n → Weight)
    (si : ∀ x y, I x y ↔ I y x) (sd : ∀ x y, D x y ↔ D y x) (sb : ∀ x y, B x y ↔ B y x)
    (swi : ∀ x y, wi x y = wi y x) (swd : ∀ x y, wd x y = wd y x) (swb : ∀ x y, wb x y = wb y x)
    (apart : ∀ u, U u → ¬U (host u))
    (inside : ∀ x y, I x y → U x ∧ U y) (outside : ∀ x y, D x y → ¬U x ∧ ¬U y)
    (partition : ∀ x y, G.adj x y = true ↔ I x y ∨ Spoke U host x y ∨ D x y ∨ B x y)
    (noBlue : ∀ x y, B x y → ¬(I x y ∨ Spoke U host x y ∨ D x y))
    (blueGood : ∀ x y, B x y → BlueComponents.localSum B wb x ≠ BlueComponents.localSum B wb y)
    (insideGood : ∀ x y, I x y → (a x).val + BlueComponents.localSum I wi x ≠
      (a y).val + BlueComponents.localSum I wi y)
    (distinct : ∀ x y, U x → U y → host x = host y →
      (a x).val + BlueComponents.localSum I wi x = (a y).val + BlueComponents.localSum I wi y → x = y)
    (forestGood : ∀ x y, D x y →
      rowSum (spokeWeight U host a) x + BlueComponents.localSum D wd x =
      rowSum (spokeWeight U host a) y + BlueComponents.localSum D wd y →
      rowSum (spokeWeight U host a) x = 0 ∧ (∀ z, D x z → y = z)) :
    ∃ L : Labelling G, BlueProper L ∧ IsMatching (Conflict L .red) := by
  classical
  let S := spokeWeight U host a
  let r : Matrix n := fun x y => (masked I wi x y + S x y) + masked D wd x y
  let b := masked B wb
  have noSpI {x y} (hi : I x y) : ¬Spoke U host x y := by
    obtain ⟨cx,cy⟩ := inside x y hi
    rintro (⟨_,eq⟩ | ⟨_,eq⟩)
    · exact apart x cx (eq ▸ cy)
    · exact apart y cy (eq ▸ cx)
  have noSpD {x y} (hd : D x y) : ¬Spoke U host x y := by
    obtain ⟨nx,ny⟩ := outside x y hd
    rintro (⟨cx,_⟩ | ⟨cy,_⟩)
    · exact nx cx
    · exact ny cy
  have noID {x y} (hi : I x y) (hd : D x y) : False := (outside x y hd).1 (inside x y hi).1
  have sz {x y} (h : ¬Spoke U host x y) : S x y = 0 := by
    have l : ¬ (U x ∧ host x = y) := fun t => h (Or.inl t)
    have rr : ¬ (U y ∧ host y = x) := fun t => h (Or.inr t)
    simp [S,spokeWeight,l,rr]
  have sl {x y} (h : Spoke U host x y) : Legal (S x y) := by
    rcases h with h|h
    · simp [S,spokeWeight,h,legal_val]
    · by_cases l : U x ∧ host x = y
      all_goals simp [S,spokeWeight,l,h,legal_val]
  have mSym (A : Rel n) (w : Fin n → Fin n → Weight) (sa : ∀ x y, A x y ↔ A y x)
      (sw : ∀ x y, w x y = w y x) (x y) : masked A w x y = masked A w y x := by
    simp only [masked,sa x y,sw x y]
  have rSym (x y) : r x y = r y x := by
    dsimp only [r,S]
    rw [mSym I wi si swi x y, spoke_symm U host a apart x y, mSym D wd sd swd x y]
  have compat : Compatible G r b := by
    intro x y
    by_cases edge : G.adj x y = true
    · rcases (partition x y).mp edge with hi | hs | hd | hb
      · have dn : ¬D x y := noID hi
        have bn : ¬B x y := fun t => noBlue x y t (.inl hi)
        exact Or.inr (Or.inl ⟨edge,by simp [r,masked,hi,dn,sz (noSpI hi),legal_val],
          by simp [b,masked,bn]⟩)
      · have ni : ¬I x y := fun t => noSpI t hs
        have nd : ¬D x y := fun t => noSpD t hs
        have bn : ¬B x y := fun t => noBlue x y t (.inr (.inl hs))
        exact Or.inr (Or.inl ⟨edge,by simpa [r,masked,ni,nd] using sl hs,by simp [b,masked,bn]⟩)
      · have ni : ¬I x y := fun t => noID t hd
        have bn : ¬B x y := fun t => noBlue x y t (.inr (.inr hd))
        exact Or.inr (Or.inl ⟨edge,by simp [r,masked,ni,hd,sz (noSpD hd),legal_val],
          by simp [b,masked,bn]⟩)
      · have no := noBlue x y hb
        simp only [not_or] at no
        exact Or.inr (Or.inr ⟨edge,by simp [r,masked,no.1,no.2.2,sz no.2.1],
          by simp [b,masked,hb,legal_val]⟩)
    · have no : ¬(I x y ∨ Spoke U host x y ∨ D x y ∨ B x y) := fun t => edge ((partition x y).mpr t)
      simp only [not_or] at no
      exact Or.inl ⟨by simpa using edge,by simp [r,masked,no.1,no.2.2.1,sz no.2.1],
        by simp [b,masked,no.2.2.2]⟩
  obtain ⟨L,red,blue,redE,blueE⟩ := pack G r b rSym (mSym B wb sb swb) compat
  have sumR (v) : colourSum L .red v =
      BlueComponents.localSum I wi v + rowSum S v + BlueComponents.localSum D wd v := by
    rw [red]
    unfold r rowSum
    rw [ofFn_add,ofFn_add]
    rfl
  have sc {v} (cv : U v) : colourSum L .red v = (a v).val + BlueComponents.localSum I wi v := by
    have no : ∀ u, masked D wd v u = 0 := fun u => by
      have hn : ¬D v u := fun t => (outside v u t).1 cv
      simp [masked,hn]
    rw [sumR, ← masked_sum D wd, empty_row _ _ no,spoke_at_client U host a apart cv]
    omega
  have sh {v} (nv : ¬U v) : colourSum L .red v = rowSum S v + BlueComponents.localSum D wd v := by
    have no : ∀ u, masked I wi v u = 0 := fun u => by
      have hn : ¬I v u := fun t => nv (inside v u t).1
      simp [masked,hn]
    rw [sumR, ← masked_sum I wi, empty_row _ _ no,Nat.zero_add]
  have redCases {x y} (e : HasColour L .red x y) : I x y ∨ Spoke U host x y ∨ D x y := by
    rcases (partition x y).mp e.1 with hi|hs|hd|hb
    · exact .inl hi
    · exact .inr (.inl hs)
    · exact .inr (.inr hd)
    · have no := noBlue x y hb
      simp only [not_or] at no
      have pos := (redE x y).mp e
      simp [r,masked,no.1,no.2.2,sz no.2.1] at pos
  refine ⟨L,?_,matching_from_spokes L U host apart ?_ ?_⟩
  · intro x y bad
    have pos := (blueE x y).mp bad.1
    have inB : B x y := by
      apply Classical.byContradiction
      intro h
      simp [b,masked,h] at pos
    apply blueGood x y inB
    simpa only [blue,b,masked_sum] using bad.2
  · intro x y cx cy eq scores
    exact distinct x y cx cy eq (by simpa only [sc cx,sc cy] using scores)
  · intro x y bad
    rcases redCases bad.1 with hi|hs|hd
    · have ⟨cx,cy⟩ := inside x y hi
      exact False.elim (insideGood x y hi (by simpa only [sc cx,sc cy] using bad.2))
    · exact .inr hs
    · have ⟨nx,ny⟩ := outside x y hd
      have ⟨zero,only⟩ := forestGood x y hd (by simpa only [sh nx,sh ny] using bad.2)
      change rowSum S x = 0 at zero
      apply Or.inl
      intro z edge
      rcases redCases edge with hi|hs|hdz
      · exact False.elim (nx (inside x z hi).1)
      · have bound := sum_ge_entry (S x) z
        change S x z ≤ rowSum S x at bound
        have legal := sl hs
        rcases legal with eq|eq <;> omega
      · exact only z hdz

end Formal22.Assembly
