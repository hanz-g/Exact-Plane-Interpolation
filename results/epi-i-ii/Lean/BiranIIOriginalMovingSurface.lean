import BiranIIOriginalFiniteTwoStageMarkedScalarExtension
import BiranIIOriginalAffineFactorOpen

/-! The exact original ordered proper and second marked blowups and their actual ground arrow, isolated from scalar witnesses. -/
namespace BiranII.OriginalMovingScalarTower
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPI.ActualPolynomialProjectiveBaseChange
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.OriginalPlaneMarkedFieldBaseChange
open BiranII.OriginalFiniteTwoStageMarkedScalarExtension
open BiranII.OriginalAffineFactorOpen
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion

structure OriginalSurface (k : Type u) [Field k] [CharZero k]
    (ι : Type v) [Fintype ι] (ρ : Type w) [Fintype ρ] where
  p : ι → k × k
  hp : Function.Injective p
  q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup)
  hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 _
  hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))

namespace OriginalSurface
variable {k : Type u} [Field k] [CharZero k] {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ]
abbrev I (S : OriginalSurface k ι ρ) := originalFiniteProjectiveCenter S.p
abbrev Y (S : OriginalSurface k ι ρ) := S.I.blowup
abbrev J (S : OriginalSurface k ι ρ) : S.Y.IdealSheafData := ⨅ i, (S.q i).ker
abbrev X (S : OriginalSurface k ι ρ) := S.J.blowup
abbrev β (S : OriginalSurface k ι ρ) : S.X ⟶ originalPlane k := S.J.blowupToBase ≫ S.I.blowupToBase
abbrev ground (S : OriginalSurface k ι ρ) : S.X ⟶ Spec (CommRingCat.of k) :=
  S.J.blowupToBase ≫ originalGlobalFirstGround S.p
abbrev U (S : OriginalSurface k ι ρ) : S.X.Opens :=
  originalOffBothCentresAffineOpen k S.I S.J

theorem beta_ground (S : OriginalSurface k ι ρ) :
    S.β ≫ Proj.toSpecCoeff (grade k) = S.ground := Category.assoc _ _ _

end OriginalSurface


end
end BiranII.OriginalMovingScalarTower
