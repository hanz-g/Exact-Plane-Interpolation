import EPIPaperICommonPlumbingInvariantStalk

/-! I, §7.2. Compatible disk coordinates along any power base change. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
open PowerSeries

section
/-! I, §7.2. Choose the root compatibly with the preceding model. -/
open TauCeti (FormalCoordinate)
variable {m : ℕ} {c : PowerSeries K}
variable {ξ : K}
variable {q : FormalCoordinate K}
open TauCeti.CompletedNodeAlgebra
variable {r : PowerSeries K →+* A} {f : A →+* SpecialChart K} {x y : A}

/-- Use a specified formal uniformizer. This extra choice is needed to
compare graph equations, not merely the two invariant rings. -/
theorem Presented.with_parameter (p : Presented r x y c)
    (k : ∀ a, f (r a) = specialize K (MvPowerSeries.C (constantCoeff a)))
    (l : f x = axis K 0) (u : f y = axis K 1) (hm : m ≠ 0)
    (hq : q.toPowerSeries^m = c) :
    ∃ d : Uniformization r f x y m, d.q = q := by
  obtain ⟨s⟩ := chart_substitution q hm
  let I := Ideal.span {relation c}
  have t : RingHom.ker s.φ = I := s.kernel hm hq
  have w : ∀ a ∈ I, s.φ a = 0 := fun _ ha => t.ge ha
  let π := Ideal.Quotient.lift I s.φ w
  let ψ := π.comp p.e.symm.toRingHom
  have incl : Function.Injective π := RingHom.lift_injective_of_ker_le_ideal I w t.le
  have d (a : Ambient K) : ψ (p.projection a) = s.φ a := by
    change π (p.e.symm (p.e _)) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  obtain ⟨onto,b₀,b₁,b₂⟩ := p.project
  refine ⟨⟨hm,q,ψ,incl.comp p.e.symm.injective,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro ξ h a
    rw [← s.image h hm]
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨z,rfl⟩ := onto b
      exact ⟨z,(d z).symm⟩
    rintro ⟨z,rfl⟩
    exact ⟨_,d z⟩
  · intro a
    rw [← b₀,d,s.base]
  · rw [← b₁,d,s.variable_eq]
  · rw [← b₂,d,s.variable_eq]
  intro a
  obtain ⟨z,rfl⟩ := onto a
  rw [d,s.special hm,← p.special k l u,RingHom.comp_apply]
end

section
/-! I, §7.2. Choose disk coordinates in a tower so that each old graph pulls back to the graph with multiplied exponent. -/
open TauCeti (FormalCoordinate)
variable {m : ℕ} {c : PowerSeries K}
variable {ξ : K}
variable {q : FormalCoordinate K}
open TauCeti.CompletedNodeAlgebra
variable {r : PowerSeries K →+* A} {f : A →+* SpecialChart K} {x y : A}
variable {n : ℕ}

theorem compatible_root [CharZero K] [IsAlgClosed K] (he : n ≠ 0)
    (q : FormalCoordinate K) (h : q.toPowerSeries^m = c) :
    ∃ q' : FormalCoordinate K, expand n he q.toPowerSeries = q'.toPowerSeries^n ∧
      q'.toPowerSeries^(m*n) = expand n he c := by
  obtain ⟨v,hv⟩ := q.exists_unit_toPowerSeries_eq_X_mul
  have e : ∃ w, IsUnit w ∧ expand n he q.toPowerSeries = X^n * w :=
    ⟨_,v.isUnit.map (expand n he),by rw [hv,map_mul,expand_X]⟩
  obtain ⟨p,s⟩ := disk_coordinate he e
  exact ⟨p,s.symm,by rw [mul_comm m n,pow_mul,s,← map_pow,h]⟩

theorem Presented.compatible [CharZero K] [IsAlgClosed K] (he : n ≠ 0)
    (p : Presented r x y (expand n he c))
    (k : ∀ a, f (r a) = specialize K (MvPowerSeries.C (constantCoeff a)))
    (l : f x = axis K 0) (u : f y = axis K 1) (hm : m ≠ 0)
    (hq : q.toPowerSeries^m = c) :
    ∃ d : Uniformization r f x y (m*n), expand n he q.toPowerSeries = d.q.toPowerSeries^n := by
  obtain ⟨v,e,b⟩ := compatible_root he q hq
  obtain ⟨d,w⟩ := p.with_parameter k l u (mul_ne_zero hm he) b
  exact ⟨d,by rw [w,e]⟩
end

end
end EPI.FastChain.Plumbing
