import EPI.SeamJacobianOpenSmooth

/-! From any one partial outside the prime to an actual smooth neighbourhood in the closed subscheme. -/
namespace EPI.Incidence.Coble.JacobianOpen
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
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.RelativeCurve
variable {K : Type u} [Field K] {R : Type u} [CommRing R]
variable {X Y Z B : Scheme.{u}}
def RegularAtPrime (F : Bin K) (x : SpecOf (Bin K)) :=
  F ∈ x.asIdeal → ∃ i, pderiv i F ∉ x.asIdeal

theorem in_kernel (F : Bin K) (z : SpecOf (CoordinateRing F)) :
    F ∈ ((JacobianOpen.cut F) z).asIdeal := by
  change Ideal.Quotient.mk (Ideal.span {F}) F ∈ z.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))]
  exact Ideal.zero_mem _

theorem criterion {F : Bin K} {x : SpecOf (Bin K)} (h : RegularAtPrime F x) :
    At (principal F) (Copies.projection K (Bin K)) x := by
  have e : (principal F).comap (𝟙 _) = (JacobianOpen.cut F).ker := by rw [comap_id,cut_ideal]
  refine (compare _ _ _ _ e x).mpr ?_
  rintro z rfl
  obtain ⟨i,t⟩ := h (in_kernel F z)
  rw [Category.id_comp,JacobianOpen.cut,quotient_over]
  exact smooth_at F i z t

end
end EPI.Incidence.Coble.JacobianOpen
