import EPIPaperISexticOriginalCobleDVRSecondOriginalGlobalReesGlue
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! The original two glued DVR families are locally Noetherian. On each
genuine affine Rees base this is finite type of the actual graded
algebra, not a separate assumption about the fixed family. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem proj_locallyNoetherian_of_finiteType
    {R A : Type u} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (G : ℕ → Submodule R A) [GradedAlgebra G] :
    IsLocallyNoetherian (Proj G) :=
  LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecCoeff (R := R) G)

private theorem rees_locallyNoetherian_of_noeth
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    IsLocallyNoetherian (Proj (reesAlgebra.grade I)) := by
  let _ : Algebra.FiniteType R (reesAlgebra I) :=
    reesAlgebra.finiteType_of_fg (IsNoetherian.noetherian I)
  exact proj_locallyNoetherian_of_finiteType (reesAlgebra.grade I)

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem originalCobleDVRFirstGlued_isLocallyNoetherian :
    IsLocallyNoetherian (originalCobleDVRFirstGlued K v) := by
  let C := originalCobleDVRFirstTwoArmCover K v
  let _ : IsLocallyNoetherian (originalCobleDVRPlane K) :=
    proj_locallyNoetherian_of_finiteType (originalCobleDVRPlaneGrading K)
  apply (isLocallyNoetherian_iff_openCover C).mpr
  intro i
  change Bool at i
  cases i
  · exact rees_locallyNoetherian_of_noeth (center (originalCobleDVRMarkedArc K v))
  · let O : (originalCobleDVRPlane K).Opens := (originalCobleDVRProjectiveCenter K v).support.compl
    have hO : IsLocallyNoetherian O.toScheme := inferInstanceAs (IsLocallyNoetherian O)
    exact hO

theorem originalCobleDVRSecondGlobalRees_isLocallyNoetherian :
    IsLocallyNoetherian (OriginalCobleDVRSecondGlobalRees K v) := by
  let F := originalCobleDVRFirstGlued K v
  let _ : IsLocallyNoetherian F := originalCobleDVRFirstGlued_isLocallyNoetherian K v
  let C := (originalCobleDVRSecondGlobalReesData K v).cover
  apply (isLocallyNoetherian_iff_openCover C).mpr
  intro U
  let I : Ideal Γ(F,U.val) := (originalCobleDVRSecondCenter K v).ideal U
  let _ : IsNoetherianRing Γ(F,U.val) := IsLocallyNoetherian.component_noetherian U
  exact rees_locallyNoetherian_of_noeth I

end EPIPaperISexticProj.E0AlgebraicSpecialization
