import EPI.SeamRelativeCurveAffine

/-! A primitive disc polynomial is regular with flat quotient. Apply this to every previously constructed expansion. -/
namespace EPI.Incidence.Coble.RelativeCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.LocalDisk
variable {K : Type u} [Field K] {m : ℕ}
theorem cancel_step {a : Bin (PowerSeries K)}
    (t : MvPolynomial.map PowerSeries.constantCoeff a ≠ 0) :
    Saturation.Cancels (stepOnPlane K) a := by
  rintro x ⟨y,v⟩
  have h : MvPolynomial.map PowerSeries.constantCoeff (a*y) = 0 :=
    (parameter_iff _).mp ⟨x,v.symm⟩
  rw [map_mul] at h
  obtain ⟨z,w⟩ := (parameter_iff y).mpr ((mul_eq_zero.mp h).resolve_left t)
  refine ⟨z,mul_left_cancel₀ (step_on_plane_ne K) ?_⟩
  rw [v,w,mul_left_comm]
  rfl

theorem flat_by_cancel [Algebra (PowerSeries K) A] {a : A}
    (h : Saturation.Cancels (algebraMap (PowerSeries K) A PowerSeries.X) a) :
    Module.Flat (PowerSeries K) (A ⧸ Ideal.span {a}) := by
  apply flat_of_parameter
  intro y t
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk _ (algebraMap (PowerSeries K) A PowerSeries.X) *
    Ideal.Quotient.mk _ x = 0 at t
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at t
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h x t))

theorem whole_relative {T : NodeLocal.Expansion K m} (v : SeamAffine.Entire T) :
    (principal (whole T)).IsRelativeEffectiveCartier
      (Copies.projection (PowerSeries K) (Bin (PowerSeries K))) := by
  refine relative _ (IsSMulRegular.of_ne_zero (original_ne v.base v.leading))
    (flat_by_cancel (cancel_step ?_))
  rw [CenterMeet.reduction]
  exact mul_ne_zero v.leading (pow_ne_zero _ v.base)

end
end EPI.Incidence.Coble.RelativeCurve
