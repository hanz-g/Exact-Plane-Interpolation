import EPI.SeamMarkedPlaneResult
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf

/-! The relative Proj of the Rees algebra of the ten moving sections, proper over the arc. -/
namespace EPI.Incidence.Coble.BlowCenter
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {X Y Z : Scheme.{u}} {j k : Ten}
abbrev Surface (W : Ten → Fin 2 → R) : Scheme.{u} := (centre W).blowup

abbrev down (W : Ten → Fin 2 → R) : Surface W ⟶ Plane R := (centre W).blowupToBase

abbrev family (W : Ten → Fin 2 → R) : Surface W ⟶ SpecOf R :=
  down W ≫ base R

theorem proper_down (W : Ten → Fin 2 → R) [IsNoetherianRing R] : IsProper (down W) := by
  have := plane_noetherian R
  exact (centre W).isProper_blowupToBase_of_isLocallyNoetherian

theorem proper_surface (W : Ten → Fin 2 → R) [IsNoetherianRing R] :
    IsProper (family W) := by
  have := proper_down W
  have := plane_proper R
  unfold family
  infer_instance

theorem noetherian (W : Ten → Fin 2 → R) [IsNoetherianRing R] :
    IsLocallyNoetherian (Surface W) := by
  have := proper_surface W
  exact LocallyOfFiniteType.isLocallyNoetherian (family W)

end
end EPI.Incidence.Coble.BlowCenter
