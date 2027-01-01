import EPI.SeamExceptionalWeightBase

/-! Local products of equations and the exceptional contribution on each marked chart. -/
namespace EPI.Incidence.Coble.ExceptionalWeight
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.Saturation
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
theorem product (a b : R) : principal (a*b) = principal a * principal b := by
  simp only [Hypersurface.principal,BlowCenter.sheaf,Ideal.map_span,Set.image_singleton,
    map_mul,← ofIdealTop_mul,Ideal.span_singleton_mul_span_singleton]

theorem power (a : R) (n : ℕ) : principal (a ^ n) = principal a ^ n := by
  simp only [Hypersurface.principal,BlowCenter.sheaf,Ideal.map_span,Set.image_singleton,
    map_pow,← ofIdealTop_pow,Ideal.span_singleton_pow]

theorem weighted_equation (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2)
    (m : Ten → ℕ) (F : Polys R) :
    (principal (X 0 ^ m j * F)).comap (within L i) =
      (weight W m).comap (entry d L i) * (principal F).comap (within L i) := by
  rw [product,power,comap_mul,comap_pow,radial_weight,StrictCurve.radius_pull]

end
end EPI.Incidence.Coble.ExceptionalWeight
