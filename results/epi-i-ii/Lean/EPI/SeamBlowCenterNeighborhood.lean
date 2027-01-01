import EPI.SeamBlowCenterSquare

/-! The open subspaces lying over the marked windows, with the full exceptional ideal. -/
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
variable (d : Separated W) (L : ProjectiveMarks.Window W j)
abbrev Above (L : ProjectiveMarks.Window W j) := Rees (radialIdeal L)

def upstairs : Above L ⟶ Surface W :=
  place _ _ (around L) (window_formula d L).symm

theorem upstairs_square :
    IsPullback (contract (radialIdeal L)) (upstairs d L) (around L) (down W) :=
  square _ _ _ _

instance upstairs_open : IsOpenImmersion (upstairs d L) := open_of_square (upstairs_square d L)

theorem upstairs_range :
    Set.range (upstairs d L) = down W ⁻¹' Set.range (around L) :=
  over_range (upstairs_square d L)

theorem upstairs_down :
    upstairs d L ≫ down W = contract (radialIdeal L) ≫ around L :=
  (upstairs_square d L).w.symm

abbrev exceptional (W : Ten → Fin 2 → R) : (Surface W).IdealSheafData :=
  (centre W).comap (down W)

theorem exceptional_cartier (W : Ten → Fin 2 → R) : (exceptional W).IsEffectiveCartier :=
  (centre W).isEffectiveCartier_comap_blowupToBase

theorem upstairs_exceptional :
    (exceptional W).comap (upstairs d L) =
      (sheaf (radialIdeal L)).comap (contract (radialIdeal L)) := by
  rw [exceptional,← comap_comp,upstairs_down,comap_comp,window_formula d]

end
end EPI.Incidence.Coble.BlowCenter
