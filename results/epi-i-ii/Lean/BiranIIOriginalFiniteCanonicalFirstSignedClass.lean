import BiranIINativeOfficialOrdinaryMarkedSignedSections
import BiranIIOriginalPlaneNonnegativeEulerInputs
import BiranIIOriginalMovingDirectionGlobalWeightedLine

/-! The canonical nonnegative original first-stage line actually used
in the moving-direction and ordinary-singleton rank proof has the
literal signed Picard class of the original first marked blowup.
Thus the first line from the signed Euler theorem and the rank theorem
are the same class, without changing any of the original centers. -/
namespace BiranII.OriginalFiniteCanonicalFirstSignedClass
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.CriticalOriginalProjectivePlaneProper EPIPaperI.OriginalLabelledPointDisjointness
open EPI.Incidence.Coble.ProperBridge EPI.ActualOpenDualFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open EPI.ActualSiteTensorSection
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeOfficialOrdinaryMarkedSignedSections
open BiranII.OriginalPlaneNonnegativeEulerInputs
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

def FirstClass
    {k : Type u} [Field k] (P : Scheme.{u}) {ι : Type w} [Fintype ι]
    (m : ι → (Spec (CommRingCat.of k) ⟶ P)) (D : P.Modules) (nV : ι → ℕ) : Prop :=
    let I : P.IdealSheafData := ⨅ j, (m j).ker
    let Y := I.blowup
    let β := I.blowupToBase
    let K : P.IdealSheafData := ∏ j, (m j).ker ^ nV j
    let Q := siteTensor ((Scheme.Modules.pullback β).obj D) (K.comap β).sheaf
    ∃ (hD : HasNativeCofinalFrames D) (hQ : HasNativeCofinalFrames Q)
      (hCart : ∀ j, ((m j).ker.comap β).IsEffectiveCartier),
      mk (⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩ : InvertibleSheaf Y) =
        LineBundleClass.pullback β
          (mk (⟨D,actual_native_cofinal_line_isInvertible D hD⟩ : InvertibleSheaf P)) *
          (∏ j, mk (hCart j).toInvertibleSheaf ^ (nV j : ℤ))

private theorem packFirst
    {k : Type u} [Field k] (P : Scheme.{u}) {ι : Type w} [Fintype ι]
    (m : ι → (Spec (CommRingCat.of k) ⟶ P)) (D : P.Modules) (nV : ι → ℕ)
    (π : P ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
    (hm : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (hD : HasNativeCofinalFrames D)
    (hQ : let I : P.IdealSheafData := ⨅ j, (m j).ker
          let K : P.IdealSheafData := ∏ j, (m j).ker ^ nV j
          HasNativeCofinalFrames
            (siteTensor ((Scheme.Modules.pullback I.blowupToBase).obj D)
              (K.comap I.blowupToBase).sheaf)) :
    FirstClass P m D nV :=
  ⟨hD,hQ,actual_native_official_ordinary_marked_nonnegative_class π m hm hDistinct D hD nV hQ⟩

theorem actual_original_finite_canonical_first_signed_class
    (p : ι → k × k) (hp : Function.Injective p) (nV : ι → ℕ) (d : ℕ) :
    FirstClass (originalPlane k) (fun j => originalPointX₀ (p j).1 (p j).2)
      (Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) (d : ℤ)) nV := by
  let π := Proj.toSpecCoeff (R := k) (EPIPaperI.ActualPlaneChartZero.grade k)
  let _ : SmoothOfRelativeDimension 2 π := smooth_space k 2
  let _ : IsProper π := original_projective_plane_to_coefficient_isProper k
  let _ : IsSeparated π := inferInstance
  let m (j : ι) := originalPointX₀ (p j).1 (p j).2
  have hm (j : ι) : m j ≫ π = 𝟙 (Spec (CommRingCat.of k)) :=
    originalPointX₀_over_coefficients (p j).1 (p j).2
  have hDistinct : Function.Injective (fun j : ι => m j (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  exact packFirst (originalPlane k) m
    (Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) (d : ℤ)) nV
    π hm hDistinct (actual_original_plane_nonnegative_cofinal k d)
    (actual_original_finite_projective_weighted_line_frames_and_finite p hp nV (d : ℤ)).1

end
end BiranII.OriginalFiniteCanonicalFirstSignedClass
