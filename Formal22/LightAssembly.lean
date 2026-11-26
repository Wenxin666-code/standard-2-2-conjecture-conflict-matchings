import Formal22.Assembly

/-! Synthesis with optional unit spokes. Each selected client contributes one
unit to its host. An unselected vertex remains a member of the interior graph. -/
namespace Formal22.LightAssembly
open Graph Assembly
variable {n : Nat}

noncomputable def bonus (P : VertexSet n) (x : Fin n) : Nat := by
  classical exact if P x then 1 else 0

noncomputable def spokes (P : VertexSet n) (host : Fin n → Fin n) : Matrix n :=
  spokeWeight P host (fun _ => .one)

private theorem spokeValue (P : VertexSet n) (host : Fin n → Fin n) (x y) :
    spokes P host x y = (by classical exact if Spoke P host x y then 1 else 0) := by
  classical
  by_cases l : P x ∧ host x=y <;> by_cases r : P y ∧ host y=x <;>
    simp [spokes,spokeWeight,Spoke,l,r,Weight.val]

private theorem clientSum (U P : VertexSet n) (host : Fin n → Fin n)
    (apart : ∀x,U x → ¬U (host x)) (selected : ∀x,P x → U x) {x : Fin n} (ux : U x) :
    rowSum (spokes P host) x = bonus P x := by
  classical
  have row : (spokes P host) x = (fun y => if host x=y then bonus P x else 0) := by
    funext y
    have no : ¬(P y ∧ host y=x) := fun h => apart y (selected y h.1) (h.2 ▸ ux)
    by_cases p : P x <;> simp [spokeValue,Spoke,bonus,p,no]
  simp [rowSum,row,pointSum]

/-- All selected spokes have weight one. The only other possible red
conflicts are components of the red graph consisting of a single edge. -/
theorem finish {G : Simple n} (U P : VertexSet n) (host : Fin n → Fin n)
    (I D B : Rel n) (wi wd wb : Fin n → Fin n → Weight)
    (si : ∀ x y, I x y ↔ I y x) (sd : ∀ x y, D x y ↔ D y x) (sb : ∀ x y, B x y ↔ B y x)
    (swi : ∀ x y, wi x y = wi y x) (swd : ∀ x y, wd x y = wd y x) (swb : ∀ x y, wb x y = wb y x)
    (apart : ∀ u, U u → ¬U (host u))
    (selected : ∀ x,P x → U x)
    (inside : ∀ x y, I x y → U x ∧ U y) (outside : ∀ x y, D x y → ¬U x ∧ ¬U y)
    (partition : ∀ x y, G.adj x y = true ↔ I x y ∨ Spoke P host x y ∨ D x y ∨ B x y)
    (noBlue : ∀ x y, B x y → ¬(I x y ∨ Spoke P host x y ∨ D x y))
    (blueGood : ∀ x y, B x y → BlueComponents.localSum B wb x ≠ BlueComponents.localSum B wb y)
    (insideGood : ∀ x y, I x y → bonus P x + BlueComponents.localSum I wi x ≠
      bonus P y + BlueComponents.localSum I wi y)
    (distinct : ∀ x y, P x → P y → host x = host y →
      bonus P x + BlueComponents.localSum I wi x = bonus P y + BlueComponents.localSum I wi y → x = y)
    (forestGood : ∀ x y, D x y →
      rowSum (spokes P host) x + BlueComponents.localSum D wd x =
      rowSum (spokes P host) y + BlueComponents.localSum D wd y →
      rowSum (spokes P host) x = 0 ∧ (∀ z, D x z → y = z)) :
    ∃ L : Labelling G, BlueProper L ∧ IsMatching (Conflict L .red) ∧
      ∀ x y, Conflict L .red x y → (L.label x y).2 = .one ∨
        ((∀ z, HasColour L .red x z → y = z) ∧ (∀ z, HasColour L .red y z → x = z)) := by
  classical
  let L : Labelling G := ⟨fun x y => if B x y then (.blue,wb x y)
      else if I x y then (.red,wi x y) else if D x y then (.red,wd x y) else (.red,.one),
    fun x y => by simp only [sb x y,si x y,sd x y,swb x y,swi x y,swd x y]⟩
  have noSpI {x y} (e : I x y) : ¬Spoke P host x y := by
    obtain ⟨ux,uy⟩ := inside _ _ e
    rintro (⟨_,h⟩|⟨_,h⟩)
    · exact apart x ux (h ▸ uy)
    · exact apart y uy (h ▸ ux)
  have noSpD {x y} (e : D x y) : ¬Spoke P host x y := by
    obtain ⟨ux,uy⟩ := outside _ _ e
    rintro (⟨px,_⟩|⟨py,_⟩)
    · exact ux (selected x px)
    · exact uy (selected y py)
  have noID {x y} (i : I x y) (d : D x y) : False := (outside _ _ d).1 (inside _ _ i).1
  have redCases {x y} (e : HasColour L .red x y) : I x y ∨ Spoke P host x y ∨ D x y := by
    rcases (partition _ _).mp e.1 with hi|hs|hd|hb
    · exact .inl hi
    · exact .inr (.inl hs)
    · exact .inr (.inr hd)
    · have c := e.2; simp [L,hb] at c
  have terms x y :
      (if G.adj x y && decide ((L.label x y).1=.red) then (L.label x y).2.val else 0) =
        (masked I wi x y + spokes P host x y) + masked D wd x y ∧
      (if G.adj x y && decide ((L.label x y).1=.blue) then (L.label x y).2.val else 0) =
        masked B wb x y := by
    rw [spokeValue]
    by_cases edge : G.adj x y=true
    · rcases (partition x y).mp edge with hi|hs|hd|hb
      · have nd : ¬D x y := noID hi
        have nb : ¬B x y := fun bh => noBlue _ _ bh (.inl hi)
        simp [L,masked,edge,hi,nd,nb,noSpI hi]
      · have ni : ¬I x y := fun ih => noSpI ih hs
        have nd : ¬D x y := fun dh => noSpD dh hs
        have nb : ¬B x y := fun bh => noBlue _ _ bh (.inr (.inl hs))
        simp [L,masked,edge,hs,ni,nd,nb,Weight.val]
      · have ni : ¬I x y := fun ih => noID ih hd
        have nb : ¬B x y := fun bh => noBlue _ _ bh (.inr (.inr hd))
        simp [L,masked,edge,ni,hd,nb,noSpD hd]
      · have no := noBlue _ _ hb
        simp only [not_or] at no
        simp [L,masked,edge,hb,no.1,no.2.1,no.2.2]
    · have no : ¬(I x y ∨ Spoke P host x y ∨ D x y ∨ B x y) :=
        fun h => edge ((partition _ _).mpr h)
      simp only [not_or] at no
      have ee : G.adj x y=false := by simpa using edge
      simp [ee,masked,no.1,no.2.1,no.2.2.1,no.2.2.2]
  have red x : colourSum L .red x =
      BlueComponents.localSum I wi x + rowSum (spokes P host) x + BlueComponents.localSum D wd x := by
    simp only [colourSum,fun y => (terms x y).1,ofFn_add]
    rfl
  have blue x : colourSum L .blue x = BlueComponents.localSum B wb x := by
    simp only [colourSum,fun y => (terms x y).2]
    rfl
  have sc {x} (ux : U x) : colourSum L .red x = bonus P x + BlueComponents.localSum I wi x := by
    have zero : rowSum (masked D wd) x = 0 := empty_row _ _ (fun y => by
      have no : ¬D x y := fun h => (outside _ _ h).1 ux
      simp [masked,no])
    rw [red,← masked_sum D wd,zero,clientSum U P host apart selected ux]
    omega
  have sh {x} (nx : ¬U x) : colourSum L .red x =
      rowSum (spokes P host) x + BlueComponents.localSum D wd x := by
    have zero : rowSum (masked I wi) x = 0 := empty_row _ _ (fun y => by
      have no : ¬I x y := fun h => nx (inside _ _ h).1
      simp [masked,no])
    rw [red,← masked_sum I wi,zero,Nat.zero_add]
  have isolated {x y} (bad : Conflict L .red x y) (hd : D x y) :
      ∀ z,HasColour L .red x z → y=z := by
    have ⟨nx,ny⟩ := outside x y hd
    have ⟨zero,only⟩ := forestGood x y hd (by simpa only [sh nx,sh ny] using bad.2)
    intro z e
    rcases redCases e with i|p|d
    · exact (nx (inside _ _ i).1).elim
    · have bound := sum_ge_entry ((spokes P host) x) z
      change spokes P host x z ≤ rowSum (spokes P host) x at bound
      simp [spokeValue,p,zero] at bound
    · exact only _ d
  have locations {x y} (bad : Conflict L .red x y) :
      Spoke P host x y ∨ ((∀ z,HasColour L .red x z → y=z) ∧ (∀ z,HasColour L .red y z → x=z)) := by
    rcases redCases bad.1 with i|p|d
    · obtain ⟨ux,uy⟩ := inside _ _ i
      exact (insideGood x y i (by simpa only [sc ux,sc uy] using bad.2)).elim
    · exact Or.inl p
    · have back : Conflict L .red y x :=
        ⟨⟨(G.symm _ _).trans bad.1.1,by rw [L.symm]; exact bad.1.2⟩,bad.2.symm⟩
      exact Or.inr ⟨isolated bad d,isolated back ((sd x y).mp d)⟩
  refine ⟨L,?_,matching_from_spokes L P host
    (fun u pu ph => apart _ (selected u pu) (selected _ ph)) ?_ ?_,?_⟩
  · intro x y bad
    have hb : B x y := by
      apply Classical.byContradiction; intro nb
      have impossible := bad.1.2
      by_cases hi : I x y <;> by_cases hd : D x y <;> simp [L,nb,hi,hd] at impossible
    exact blueGood _ _ hb (by simpa only [blue] using bad.2)
  · intro x y px py eq scores
    exact distinct x y px py eq (by simpa only [sc (selected _ px),sc (selected _ py)] using scores)
  · intro x y h
    exact (locations h).elim Or.inr (fun sep => Or.inl sep.1)
  · intro x y h
    rcases locations h with p|both
    · have ni : ¬I x y := fun ih => noSpI ih p
      have nd : ¬D x y := fun dh => noSpD dh p
      have nb : ¬B x y := fun bh => noBlue _ _ bh (.inr (.inl p))
      exact Or.inl (by simp [L,nb,ni,nd])
    · exact Or.inr both

end Formal22.LightAssembly
