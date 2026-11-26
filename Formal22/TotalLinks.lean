import Formal22.TotalLevels

/-! Counts for adding, in one step, all edges of the star cover of a score layer. -/
namespace Formal22.Total

open Graph

variable {n : Nat}

def addLinks (H : Fin n → Fin n → Prop) (U : Fin n → Prop) (host : Fin n → Fin n)
    (u v : Fin n) : Prop := H u v ∨ (U u ∧ v=host u) ∨ (U v ∧ u=host v)

section
variable {H : Fin n → Fin n → Prop} {U : Fin n → Prop} {host : Fin n → Fin n}
  {c : Fin n → Nat} {k : Nat}

theorem links_client (hi : ∀ u,U u → k<c u) (atHost : ∀ u,U u → c (host u)=k)
    (oldTarget : ∀u v,H u v → k<c v) {u} (hu : U u) :
    Finite.card (addLinks H U host u) = Finite.card (H u)+1 := by
  have eq : ∀v,addLinks H U host u v ↔ H u v ∨ v=host u := by
    intro v
    constructor
    · rintro (hold | ⟨_,e⟩ | ⟨hv,e⟩)
      · exact Or.inl hold
      · exact Or.inr e
      · have h1 := hi u hu
        have h2 := atHost v hv
        rw [e] at h1
        omega
    · rintro (hold|e)
      · exact Or.inl hold
      · exact Or.inr (Or.inl ⟨hu,e⟩)
  rw [Finite.card_congr eq,Finite.card_union,Finite.card_singleton]
  rintro v hv rfl
  have old := oldTarget u (host u) hv
  have low := atHost u hu
  omega

theorem links_host (hi : ∀ u,U u → k<c u)
    (oldSource : ∀u v,H u v → k<c u) {u} (xu : c u=k) :
    Finite.card (addLinks H U host u) = Finite.card (fun v => U v ∧ host v=u) := by
  apply Finite.card_congr
  intro v
  constructor
  · rintro (old|⟨hu,_⟩|⟨hv,e⟩)
    · have h := oldSource u v old
      omega
    · have h := hi u hu
      omega
    · exact ⟨hv,e.symm⟩
  · exact fun ⟨hv,e⟩ => Or.inr (Or.inr ⟨hv,e.symm⟩)

theorem links_other (atHost : ∀ u,U u → c (host u)=k) {u} (hu : ¬U u) (xu : c u≠k) :
    Finite.card (addLinks H U host u) = Finite.card (H u) := by
  apply Finite.card_congr
  intro v
  constructor
  · rintro (old|⟨h,_⟩|⟨hv,e⟩)
    · exact old
    · exact (hu h).elim
    · exact (xu (e ▸ atHost v hv)).elim
  · exact Or.inl

theorem links_lower_grows (hi : ∀ u,U u → k<c u) (atHost : ∀ u,U u → c (host u)=k)
    (oldTarget : ∀u v,H u v → k<c v) {u} (hu : U u) :
    Finite.card (fun v => H u v ∧ c v<c u) <
      Finite.card (fun v => addLinks H U host u v ∧ c v<c u) := by
  apply Finite.card_strict (fun v ⟨hold,low⟩ => ⟨Or.inl hold,low⟩)
  have h1 := hi u hu
  have h2 := atHost u hu
  refine ⟨host u,⟨Or.inr (Or.inl ⟨hu,rfl⟩),by omega⟩,?_⟩
  intro hold
  have h3 := oldTarget u (host u) hold.1
  omega
end
end Formal22.Total
