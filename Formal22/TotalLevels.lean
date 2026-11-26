import Formal22.TotalCover

/-! The increasing score classes in the Deng–Qiu construction, specialized to one
unit of available increment on every vertex and edge. -/
namespace Formal22.Total

open Graph

variable {n : Nat}

private theorem largestNat (P : Nat → Prop) (N : Nat) (h : ∃ j, j ≤ N ∧ P j) :
    ∃ j, P j ∧ ∀ k, k ≤ N → P k → k ≤ j := by
  classical
  induction N with
  | zero =>
    obtain ⟨j,hj,pj⟩ := h
    exact ⟨j,pj,fun k hk _ => by omega⟩
  | succ N ih =>
    by_cases top : P (N+1)
    · exact ⟨N+1,top,fun _ hk _ => hk⟩
    · have reduce {j} (hj : j ≤ N+1) (pj : P j) : j ≤ N := by
        apply Classical.byContradiction
        intro above
        obtain rfl : j = N+1 := by omega
        exact top pj
      obtain ⟨j,hj,pj⟩ := h
      obtain ⟨m,pm,hm⟩ := ih ⟨j,reduce hj pj,pj⟩
      exact ⟨m,pm,fun _ hk pk => hm _ (reduce hk pk) pk⟩

private theorem chooseLevel (G : Simple n) (eligible : Fin n → Prop) (φ : Fin n → Nat) :
    ∃ I : Fin n → Prop, (∀ x,I x → eligible x) ∧ Independent G I ∧
      ((∃ x,eligible x) → ∃ x,I x) ∧
      ∀ T : Fin n → Prop, (∀ x,T x → eligible x) → Independent G T → mass φ T ≤ mass φ I := by
  classical
  let Adm := fun (I : Fin n → Prop) => (∀ x,I x → eligible x) ∧ Independent G I ∧
    ((∃ x,eligible x) → ∃ x,I x)
  have any : ∃ I,Adm I := by
    by_cases ex : ∃ x,eligible x
    · obtain ⟨x,hx⟩ := ex
      exact ⟨fun u => u=x,fun _ e => e ▸ hx,fun _ _ e f => e ▸ f ▸ G.loopless x,
        fun _ => ⟨x,rfl⟩⟩
    · exact ⟨fun _ => False,fun _ h => h.elim,fun _ _ h => h.elim,fun h => (ex h).elim⟩
  let P := fun j => ∃ I,Adm I ∧ mass φ I = j
  obtain ⟨Z,az⟩ := any
  obtain ⟨_,⟨I,ai,rfl⟩,maximal⟩ := largestNat P (mass φ eligible)
    ⟨mass φ Z,mass_mono φ az.1,Z,az,rfl⟩
  refine ⟨I,ai.1,ai.2.1,ai.2.2,?_⟩
  intro T sub ind
  by_cases ex : ∃x,T x
  · exact maximal _ (mass_mono φ sub) ⟨T,⟨sub,ind,fun _ => ex⟩,rfl⟩
  · exact mass_mono φ (fun x hx => (ex ⟨x,hx⟩).elim)

private structure OnLevels (G : Simple n) (b : Fin n → Nat) (S : Fin n → Prop)
    (first : Nat) (c : Fin n → Nat) : Prop where
  lower : ∀ u,S u → first ≤ c u ∧ b u ≤ c u
  proper : ∀ u v,S u → S v → G.adj u v = true → c u ≠ c v
  maximum : ∀ t,first ≤ t → ∀ T : Fin n → Prop,
    (∀ u,T u → S u ∧ b u ≤ t ∧ t ≤ c u) → Independent G T →
    mass (fun u => t-b u) T ≤ mass (fun u => t-b u) (fun u => S u ∧ c u=t)

private theorem fillLevels (G : Simple n) (b : Fin n → Nat) (M : Nat) (hm : ∀ u,b u ≤ M)
    (S : Fin n → Prop) (i : Nat) : ∃ c, OnLevels G b S i c := by
  classical
  by_cases someS : ∃u,S u
  · let eligible := fun u => S u ∧ b u ≤ i
    obtain ⟨I,subI,indI,nonempty,maxI⟩ := chooseLevel G eligible (fun u => i-b u)
    let R := fun u => S u ∧ ¬I u
    have smaller : Finite.card R + (M-(i+1)) < Finite.card S + (M-i) := by
      have mono := Finite.card_mono (p:=R) (q:=S) (fun u h => h.1)
      by_cases hi : i<M
      · omega
      · obtain ⟨x,hx⟩ := someS
        have xm := hm x
        obtain ⟨z,hz⟩ := nonempty ⟨x,hx,by omega⟩
        have strict := Finite.card_strict (p:=R) (q:=S) (fun u h => h.1)
          ⟨z,(subI z hz).1,fun h => h.2 hz⟩
        omega
    obtain ⟨c,tail⟩ := fillLevels G b M hm R (i+1)
    let c' := fun u => if I u then i else c u
    have inI (u) (hu : I u) : c' u=i := if_pos hu
    have inR (u) (hu : R u) : c' u=c u := if_neg hu.2
    refine ⟨c',?_,?_,?_⟩
    · intro u su
      by_cases hu : I u
      · rw [inI u hu]
        exact ⟨Nat.le_refl _,(subI u hu).2⟩
      · rw [inR u ⟨su,hu⟩]
        have h := tail.lower u ⟨su,hu⟩
        omega
    · intro u v su sv edge
      by_cases hu : I u <;> by_cases hv : I v
      · rw [indI u v hu hv] at edge
        contradiction
      · rw [inI u hu,inR v ⟨sv,hv⟩]
        have low := tail.lower v ⟨sv,hv⟩
        omega
      · rw [inR u ⟨su,hu⟩,inI v hv]
        have low := tail.lower u ⟨su,hu⟩
        omega
      · rw [inR u ⟨su,hu⟩,inR v ⟨sv,hv⟩]
        exact tail.proper u v ⟨su,hu⟩ ⟨sv,hv⟩ edge
    · intro t hit T sub ind
      by_cases eq : t=i
      · subst t
        have levels : ∀u,(S u ∧ c' u = i) ↔ I u := by
          intro u
          constructor
          · intro ⟨su,eq⟩
            apply Classical.byContradiction
            intro hn
            rw [inR u ⟨su,hn⟩] at eq
            have low := tail.lower u ⟨su,hn⟩
            omega
          · exact fun h => ⟨(subI u h).1,inI u h⟩
        rw [mass_congr _ levels]
        exact maxI T (fun u hu => ⟨(sub u hu).1,(sub u hu).2.1⟩) ind
      · have hit' : i+1 ≤ t := by omega
        have outside (u) (hu : t ≤ c' u) : ¬I u := by
          intro iu
          rw [inI u iu] at hu
          omega
        have levels : ∀u,(S u ∧ c' u=t) ↔ (R u ∧ c u=t) := by
          intro u
          constructor
          · intro ⟨su,e⟩
            have ru : R u := ⟨su,outside u (by omega)⟩
            exact ⟨ru,(inR u ru).symm.trans e⟩
          · exact fun ⟨ru,e⟩ => ⟨ru.1,(inR u ru).trans e⟩
        rw [mass_congr _ levels]
        apply tail.maximum t hit' T _ ind
        intro u hu
        obtain ⟨su,bu,cu⟩ := sub u hu
        have ru : R u := ⟨su,outside u cu⟩
        exact ⟨ru,bu,(inR u ru) ▸ cu⟩
  · refine ⟨fun _ => i, fun u su => (someS ⟨u,su⟩).elim,
      fun u _ su => (someS ⟨u,su⟩).elim,?_⟩
    exact fun t _ T sub _ => mass_mono _ (fun u hu => (someS ⟨u,(sub u hu).1⟩).elim)
termination_by Finite.card S + (M-i)
decreasing_by exact smaller

/-- At score level t, the assigned independent class maximizes the total available
increment t-b among independent subsets of the eligible remaining vertices. -/
structure ScoreLevels (G : Simple n) (b c : Fin n → Nat) : Prop where
  lower : ∀u,b u ≤ c u
  proper : ∀ u v,G.adj u v=true → c u ≠ c v
  maximum : ∀ t (T : Fin n → Prop), (∀ u,T u → b u ≤ t ∧ t ≤ c u) →
    Independent G T → mass (fun u => t-b u) T ≤ mass (fun u => t-b u) (fun u => c u=t)

theorem existsScoreLevels (G : Simple n) (b : Fin n → Nat) : ∃ c, ScoreLevels G b c := by
  obtain ⟨c,levels⟩ := fillLevels G b (mass b (fun _ => True))
    (fun u => by rw [← mass_singleton b u]; exact mass_mono _ (fun _ _ => trivial))
    (fun _ => True) 0
  refine ⟨c,fun u => (levels.lower _ trivial).2,fun u v => levels.proper u v trivial trivial,?_⟩
  intro t T sub ind
  have h := levels.maximum t (Nat.zero_le _) T (fun u hu => ⟨trivial,sub u hu⟩) ind
  exact Nat.le_trans h (mass_mono _ (fun _ hu => hu.2))

end Formal22.Total
