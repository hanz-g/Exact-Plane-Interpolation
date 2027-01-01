import BiranIIOriginalFiniteCanonicalFirstSignedClass
import BiranIIOriginalFiniteTwoStageSignedPicardIntersection
import BiranIIOriginalFiniteTwoStageTotalClassEulerFamily

/-! Literal original signed two-stage class of the canonical first
weighted line. Unlike a comparison only for nonnegative second
weights, this retains the signed near divisor powers of q:13 and q:7.
The actual first/second blowups and every supplied Cartier ideal are
identical on the two sides; the only step is the already established
canonical first class and the native Picard pullback product law. -/
namespace BiranII.OriginalFiniteTwoStageWeightedSignedClass
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalFiniteCanonicalFirstSignedClass
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.NativeCofinalLineOfficialInvertible EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι] {ρ : Type z} [Fintype ρ]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_finite_two_stage_weighted_signed_class
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (nV : ι → ℕ) (D : ℕ) (nH : ρ → ℤ)
    (hQ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (originalFiniteProjectiveCenter p).blowup (originalFiniteProjectiveWeightedLine p nV D))
    (hCart₁ : ∀ j, ((originalPointX₀ (p j).1 (p j).2).ker.comap
      (originalFiniteProjectiveCenter p).blowupToBase).IsEffectiveCartier)
    (hCart₂ : ∀ r, ((q r).ker.comap
      (⨅ b, (q b).ker : (originalFiniteProjectiveCenter p).blowup.IdealSheafData).blowupToBase).IsEffectiveCartier) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let I₂ : Y.IdealSheafData := ⨅ r, (q r).ker
    let β := I₂.blowupToBase
    let Q := originalFiniteProjectiveWeightedLine p nV D
    LineBundleClass.pullback β (mk (⟨Q,hQ⟩ : InvertibleSheaf Y)) *
      (∏ r, mk (hCart₂ r).toInvertibleSheaf ^ nH r) =
        originalFiniteTwoStageSignedClass p q hCart₁ hCart₂ (D : ℤ)
          (fun j => (nV j : ℤ)) nH := by
  classical
  intro Y I₂ β Q
  let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
  have hFC := actual_original_finite_canonical_first_signed_class p hp nV D
  dsimp only [FirstClass] at hFC
  obtain ⟨hD,_hQ',_hCart₁',hFC'⟩ := hFC
  let QB : InvertibleSheaf Y := ⟨Q,hQ⟩
  let DP : InvertibleSheaf (originalPlane k) :=
    ⟨Proj.twistingSheaf (grade k) (D : ℤ),actual_native_cofinal_line_isInvertible _ hD⟩
  let E₁ (j : ι) : LineBundleClass Y := mk (hCart₁ j).toInvertibleSheaf
  let E₂ (r : ρ) : LineBundleClass I₂.blowup := mk (hCart₂ r).toInvertibleSheaf
  have hQB : mk QB = LineBundleClass.pullback β₁ (mk DP) *
      ∏ j, E₁ j ^ (nV j : ℤ) := hFC'
  have hDP : mk DP = originalPlaneHyperplaneClass k ^ (D : ℤ) :=
    actual_original_plane_twist_class k D
  have hQB' : mk QB =
      LineBundleClass.pullback β₁ (originalPlaneHyperplaneClass k ^ (D : ℤ)) *
        ∏ j, E₁ j ^ (nV j : ℤ) := by
    rw [hQB,hDP]
  have hP : LineBundleClass.pullback β (∏ j, E₁ j ^ (nV j : ℤ)) =
      ∏ j, LineBundleClass.pullback β (E₁ j ^ (nV j : ℤ)) :=
    map_prod (LineBundleClass.pullbackHom β) (fun j => E₁ j ^ (nV j : ℤ)) Finset.univ
  change LineBundleClass.pullback β (mk QB) * (∏ r, E₂ r ^ nH r) =
    LineBundleClass.pullback (β ≫ β₁) (originalPlaneHyperplaneClass k) ^ (D : ℤ) *
      (∏ j, LineBundleClass.pullback β (E₁ j) ^ (nV j : ℤ)) *
      ∏ r, E₂ r ^ nH r
  rw [hQB',LineBundleClass.pullback_mul,hP]
  simp only [LineBundleClass.pullback_zpow,LineBundleClass.pullback_comp]

end
end BiranII.OriginalFiniteTwoStageWeightedSignedClass
