import EPI.SeamSaturationResult

/-! The strict curve as the kernel of the morphism from the blowup of the original subscheme, with its unchanged complement. -/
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
def transform (W : Ten → Fin 2 → R) (J : (Plane R).IdealSheafData) :
    (Surface W).IdealSheafData := ((centre W).blowupMap J.subschemeι).ker

theorem closure (W : Ten → Fin 2 → R) (J : (Plane R).IdealSheafData) :
    transform W J = close (J.comap (down W)) (BlowCenter.exceptional W).support.compl :=
  ker_blowupMap_subschemeι_eq_map_comap _ _

variable [IsNoetherianRing R]

theorem on_open (J : (Plane R).IdealSheafData) {Y : Scheme.{u}}
    (g : Y ⟶ Surface W) [Flat g] :
    (transform W J).comap g = close (J.comap (g ≫ down W))
      ((BlowCenter.exceptional W).comap g).support.compl := by
  have := BlowCenter.noetherian W
  rw [closure,flat_open,comap_comp J,← compl_support_comap]

theorem on_plain (W : Ten → Fin 2 → R) (J : (Plane R).IdealSheafData) :
    (transform W J).comap (plain W) = J.comap (outside W).ι := by
  have := BlowCenter.noetherian W
  rw [closure,BlowCenter.exceptional,compl_support_comap]
  change (close _ (down W ⁻¹ᵁ outside W)).comap _ = _
  rw [← plain_range,Saturation.along,comap_map_of_flat_of_mono,← comap_comp,plain_down]

theorem proper (W : Ten → Fin 2 → R) (J : (Plane R).IdealSheafData) :
    IsProper ((transform W J).subschemeι ≫ family W) := by
  have := proper_surface W
  infer_instance

end
end EPI.Incidence.Coble.StrictCurve
