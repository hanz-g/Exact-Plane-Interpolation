import EPI.SeamExceptionalLineOverlay

/-! The labelled affine lines are actual open subschemes of the entire exceptional divisor over the ten points. -/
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
variable (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2)
abbrev Divisor (W : Ten → Fin 2 → R) := (BlowCenter.exceptional W).subscheme

abbrev inc (W : Ten → Fin 2 → R) : Divisor W ⟶ Surface W :=
  (BlowCenter.exceptional W).subschemeι

abbrev toGround (W : Ten → Fin 2 → R) : Divisor W ⟶ SpecOf R :=
  inc W ≫ BlowCenter.family W

theorem identify :
    (inc W).ker.comap (entry d L i) = (inside L i).ker := by
  rw [inc,ker_subschemeι,entry_exceptional,inside_ideal]

def direction : SpecOf (Linear R) ⟶ Divisor W :=
  overlay _ _ _ (identify d L i)

theorem direction_square : IsPullback (inside L i) (direction d L i) (entry d L i) (inc W) :=
  overlay_square _ _ _ _

instance direction_open : IsOpenImmersion (direction d L i) :=
  open_of_square (direction_square d L i)

theorem direction_range :
    Set.range (direction d L i) = inc W ⁻¹' Set.range (entry d L i) :=
  over_range (direction_square d L i)

theorem direction_inc :
    direction d L i ≫ inc W = inside L i ≫ entry d L i := (direction_square d L i).w.symm

theorem direction_base :
    direction d L i ≫ toGround W = Copies.projection R (Linear R) := by
  rw [toGround,← Category.assoc,direction_inc,Category.assoc,inside_base]

theorem direction_mark :
    direction d L i ≫ inc W ≫ down W = Copies.projection R (Linear R) ≫ markedPoint (W j) := by
  rw [← Category.assoc,direction_inc,Category.assoc,inside_over]

end
end EPI.Incidence.Coble.ExceptionalLine
