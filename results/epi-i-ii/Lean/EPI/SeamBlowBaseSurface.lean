import EPI.SeamBlowBaseSquare

/-! The marked blowup and the full exceptional ideal commute with every ring homomorphism, including residue maps. -/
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
def planeMap : Plane S ⟶ Plane R := PlaneBase.project σ 2

theorem center (d : Separated W) :
    centre (PlaneBase.change σ W) = (centre W).comap (planeMap σ) := center_change σ d

include d in
theorem after : CartierAfter (centre W) (planeMap σ) := by
  have p := projective_square σ 2
  have r := ExceptionalLine.relative d
  exact preserved (centre W) (project σ 2) p r

def transfer (d : Separated W) : Surface (PlaneBase.change σ W) ⟶ Surface W :=
  @blowupMapOfEq (Plane R) (Plane S) (centre W) (planeMap σ)
    (centre (PlaneBase.change σ W)) (center σ d)


end
end EPI.Incidence.Coble.BlowBase
