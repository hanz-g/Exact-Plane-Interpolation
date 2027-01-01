import EPIPaperISexticOriginalCobleActualManuscriptRankLiteralOperands
import EPIPaperISexticOriginalCobleWActualNamedHomSheafThroughObjects
import EPICobleManuscriptCriticalStripArithmetic

/-! Paper I (13.1) and §13.3: the actual selected ruled extending Hom is the precise named (h,q)
line required by the literal matrix-rank theorem. This discharges its eW premise on the original
critical strip, independently of the physical pair-row proof. No new choice of surface, marking
or canonical polynomial cell. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPI.CobleManuscriptArithmetic
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_Coble_critical_strip_actual_named_rank_iso
    (d m : ℕ) (hx : 0≤x d m) (hr : 0<r d m) (hr₂ : 0<r2 d m) :
    Nonempty (CobleNamedRankLiteralScope.NamedIso K d (t d m) (h d m)) := by
  have hDeg : originalCobleWNativeExtendingHomDegree d (t d m) = (h d m : ℤ) :=
    (original_critical_strip_arithmetic d m hx hr hr₂).1.symm
  obtain ⟨e⟩ := original_Coble_W_actual_named_Hom_sheaf_through_objects K d (t d m)
  let D (a : ℤ) :=
    originalCobleWNamedBidegreeLine K (originalCobleDVRActualEulerCechArc K)
      (originalCobleDVRSecondActualEulerProjection K) a (d/6)
  exact ⟨e ≪≫ eqToIso (congrArg D hDeg)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
