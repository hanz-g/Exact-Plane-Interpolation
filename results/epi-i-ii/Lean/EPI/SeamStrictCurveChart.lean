import EPI.SeamStrictCurveSchemes

/-! A criterion for computing the strict ideal on every marked chart, independent of the particular window. -/
namespace EPI.Incidence.Coble.StrictCurve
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
variable {J : (Plane R).IdealSheafData} {F G : Polys R} {n : ℕ}
variable (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2)

theorem total (h : J.comap (front R) = principal F)
    (a : radial (W j) i F = X 0 ^ n * G) :
    J.comap (entry d L i ≫ down W) = (principal (X 0 ^ n * G)).comap (within L i) := by
  rw [entry_down,comap_comp,comap_comp,h,pull,a]

theorem radius_pull :
    (BlowCenter.exceptional W).comap (entry d L i) =
      (principal (X 0 : Polys R)).comap (within L i) := by
  rw [entry_exceptional,within,pull]
  rfl

variable [IsNoetherianRing R]

theorem on_entry (h : J.comap (front R) = principal F)
    (a : radial (W j) i F = X 0 ^ n * G) (r : Cancels (X 0) G) :
    (transform W J).comap (entry d L i) = (principal G).comap (within L i) := by
  rw [on_open _ (entry d L i),total d L i h a,radius_pull,compl_support_comap,
    ← flat_open,principal_closure r]

end
end EPI.Incidence.Coble.StrictCurve
