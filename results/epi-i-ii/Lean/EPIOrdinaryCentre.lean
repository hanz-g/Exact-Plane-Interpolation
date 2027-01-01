import EPISmoothPointCentre
import EPI.SeamBlowCenterSurface

/-! The ten ordinary sections form a closed étale centre on the projective plane. -/
namespace EPI.Incidence.Coble.CentreCohomology
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {W : Ten → Fin 2 → K}

theorem plane_pairs (d : Separated W) : Pairs (centre W) := by
  have := marks_closed d
  have := centre_etale W
  exact smooth_points (base K) (plane_smooth K) (ProjectiveMarks.marks W)

end
end EPI.Incidence.Coble.CentreCohomology
