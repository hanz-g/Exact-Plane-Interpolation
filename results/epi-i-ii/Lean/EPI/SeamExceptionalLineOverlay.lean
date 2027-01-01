import EPI.SeamExceptionalLineInside

/-! An exact identification of the ideal gives a cartesian comparison with the original closed subscheme. -/
namespace EPI.Incidence.Coble.ExceptionalLine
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
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
variable {A B Y Z : Scheme.{u}}
variable (m : A ⟶ B) (f : B ⟶ Y) (ι : Z ⟶ Y) [IsClosedImmersion ι]
variable (h : ι.ker.comap f = m.ker)

def overlay (h : ι.ker.comap f = m.ker) : A ⟶ Z :=
  IsClosedImmersion.lift ι (m ≫ f) (by rw [Scheme.Hom.ker_comp,le_map_iff_comap_le,h])

theorem overlay_fac : overlay m f ι h ≫ ι = m ≫ f := IsClosedImmersion.lift_fac _ _ _

theorem overlay_square [IsClosedImmersion m] :
    IsPullback m (overlay m f ι h) f ι :=
  isPullback_of_isClosedImmersion m ι _ f (overlay_fac _ _ _ _).symm h

instance overlay_open [IsClosedImmersion m] [IsOpenImmersion f] :
    IsOpenImmersion (overlay m f ι h) := open_of_square (overlay_square m f ι h)

theorem overlay_range [IsClosedImmersion m] :
    Set.range (overlay m f ι h) = ι ⁻¹' Set.range f :=
  over_range (overlay_square m f ι h)

end
end EPI.Incidence.Coble.ExceptionalLine
