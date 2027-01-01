import EPI.SeamBlowBaseSurface

/-! Comparison with the projection to the original plane. -/
namespace EPI.Incidence.Coble.BlowBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.PlaneBase
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable (σ : R →+* S) (d : Separated W)
theorem plane_square (σ : R →+* S) :
    IsPullback (planeMap σ) (ProjectiveMarks.base S) (ProjectiveMarks.base R) (ofRing σ) :=
  projective_square σ 2

theorem over_plane :
    IsPullback (down (PlaneBase.change σ W)) (transfer σ d) (planeMap σ) (down W) :=
  @specified (Plane R) (Plane S) (centre W) (planeMap σ) (after σ d)
    (centre (PlaneBase.change σ W)) (center σ d)

theorem surface_square :
    IsPullback (transfer σ d) (BlowCenter.family (PlaneBase.change σ W))
      (BlowCenter.family W) (ofRing σ) :=
  (over_plane σ d).flip.paste_vert (plane_square σ)

theorem exceptional_change :
    (BlowCenter.exceptional W).comap (transfer σ d) =
      BlowCenter.exceptional (PlaneBase.change σ W) := by
  change ((centre W).comap (down W)).comap (transfer σ d) =
    (centre (PlaneBase.change σ W)).comap (down (PlaneBase.change σ W))
  rw [← comap_comp,← (over_plane σ d).w,comap_comp,center σ d]

end
end EPI.Incidence.Coble.BlowBase
