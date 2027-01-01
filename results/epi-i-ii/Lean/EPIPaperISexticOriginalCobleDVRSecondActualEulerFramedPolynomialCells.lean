import EPIPaperISexticOriginalCobleDVRSecondGlobalWPolynomialReadback
import EPIPaperISexticOriginalCobleDVRSecondActualEulerPolynomialCells
import EPIPaperISexticOriginalCobleWNativeHomGeometry

/-! Bind the original canonical native source/target frames to the actual four polynomial cells
just constructed on the same original W. The actual v, p_y, p_z, cell arrow, field coefficient
and affine ring are no longer input. Only the local physical target frames remain a named gate. -/
noncomputable section
namespace EPI.ActualOpenRangeIso
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

def isoOfOpenRangeEq {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (U : Y.Opens) (h : j.opensRange = U) : U.toScheme ≅ X := by
  subst U
  exact j.isoOpensRange.symm

theorem isoOfOpenRangeEq_over {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (U : Y.Opens) (h : j.opensRange = U) :
    (isoOfOpenRangeEq j U h).inv ≫ U.ι = j := by
  subst U
  exact j.isoOpensRange_hom_ι

theorem nonempty_of_actual_open {X Y : Scheme.{u}} [Nonempty X]
    (j : X ⟶ Y) [IsOpenImmersion j] (U : Y.Opens) (h : j.opensRange = U) :
    (U : Set Y).Nonempty := by
  subst U
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨j x,Set.mem_range_self x⟩

end EPI.ActualOpenRangeIso

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open EPI.ActualOpenRangeIso
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev U (p : Cell.{u}) := C K (v K) (z K) p
private abbrev j (p : Cell.{u}) := originalCobleDVRSecondActualEulerPolynomialCell K p.1.down p.2.down
private abbrev P := Spec (CommRingCat.of ((K[X])[X]))
private theorem hj (p : Cell.{u}) : (j K p).opensRange = U K p :=
  originalCobleDVRSecondActualEulerPolynomialCell_range K p.1.down p.2.down
private abbrev e (p : Cell.{u}) : (U K p).toScheme ≅ P K :=
  isoOfOpenRangeEq (j K p) (U K p) (hj K p)

theorem original_Coble_actual_Euler_cell_affine_arrow (p : Cell.{u}) :
    (e K p).inv ≫ (U K p).ι = j K p :=
  isoOfOpenRangeEq_over (j K p) (U K p) (hj K p)

private theorem hne (p : Cell.{u}) : (U K p : Set (W K (v K))).Nonempty := by
  have : Nonempty (P K : Scheme.{u}) := by
    change Nonempty (PrimeSpectrum ((K[X])[X]))
    infer_instance
  exact nonempty_of_actual_open (j K p) (U K p) (hj K p)

private theorem hK (p : Cell.{u}) :
    (e K p).inv ≫ ((U K p).ι ≫ originalCobleSecondWToK K (v K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K ((K[X])[X]))) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g => g ≫ originalCobleSecondWToK K (v K))
      (original_Coble_actual_Euler_cell_affine_arrow K p)).trans
        (originalCobleDVRSecondActualEulerPolynomialCell_over_K K p.1.down p.2.down))

def originalCobleDVRSecondActualEulerFramedPolynomialCell
    (d t : ℕ) (b : TargetFrames K (v K) (z K) d) (p : Cell.{u}) :
    OriginalCobleActualWPolynomialFrameChart K (v K) d t where
  U := U K p
  nonempty := hne K p
  affine := e K p
  over_K := hK K p
  sourceFrame := sourceFrame K (v K) (z K) t p
  targetFrame := b p

theorem original_Coble_actual_Euler_framed_cell_arrow
    (d t : ℕ) (b : TargetFrames K (v K) (z K) d) (p : Cell.{u}) :
    let P := originalCobleDVRSecondActualEulerFramedPolynomialCell K d t b p
    P.affine.inv ≫ P.U.ι = j K p :=
  original_Coble_actual_Euler_cell_affine_arrow K p

end EPIPaperISexticProj.E0AlgebraicSpecialization
