import BiranIIOriginalFiniteCanonicalFirstSignedClass
import BiranIIOriginalFiniteTwoStageTotalClassEulerFamily
import BiranIIOriginalFiniteFirstCanonicalPolynomialReadback
import EPIPaperICommonNefBetti

/-! Prop 4.5: the same total hyperplane and actual ordinary exceptional
classes of the literal Fin3 plane blowup, with the given exact ordered
marks, read the native H0 of their weighted line as the actual polynomial
jet kernel. No very-general hypothesis, new model, or interpolation
assertion is required: this is a class and sections readback. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.GeometricNef
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalFiniteCanonicalFirstSignedClass
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteFirstCanonicalPolynomialReadback
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeIdealLineMultiplication
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open BiranII.OriginalSelectedPlaneHomogeneousSections
open EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_ordinary_total_transform_hZero_planeDim
    {k : Type u} [Field k] {n : ℕ}
    (p : Fin n → k × k) (hp : Function.Injective p)
    (hCart : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap
      (originalFiniteProjectiveCenter p).blowupToBase).IsEffectiveCartier)
    (d : ℕ) (m : Fin n → ℕ) :
    let I := originalFiniteProjectiveCenter p
    let X := I.blowup
    let β := I.blowupToBase
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ Proj.toSpecCoeff (grade k)⟩
    let H := LineBundleClass.pullback β (originalPlaneHyperplaneClass k)
    let E (i : Fin n) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
    betti k (H ^ (d : ℤ) * ∏ i, E i ^ (-(m i : ℤ))) 0 =
      planeDim m p (d+1) := by
  classical
  intro I X β overX H E
  let _ : X.Over (Spec (.of k)) := overX
  let U := Proj.twistingSheaf (grade k) (d : ℤ)
  let Q := originalFiniteProjectiveWeightedLine p m (d : ℤ)
  have hFC := actual_original_finite_canonical_first_signed_class p hp m d
  dsimp only [FirstClass] at hFC
  obtain ⟨hD,hQ,hCart',hFC'⟩ := hFC
  have hEq : hCart' = hCart := Subsingleton.elim _ _
  subst hCart'
  let DU : InvertibleSheaf (originalPlane k) :=
    ⟨U,actual_native_cofinal_line_isInvertible U hD⟩
  let L : InvertibleSheaf X := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
  have hClass : mk L = LineBundleClass.pullback β (mk DU) *
      ∏ i, mk (hCart i).toInvertibleSheaf ^ (m i : ℤ) := hFC'
  have hDU : mk DU = originalPlaneHyperplaneClass k ^ (d : ℤ) :=
    actual_original_plane_twist_class k d
  have hDClass : mk L = H ^ (d : ℤ) * ∏ i, E i ^ (-(m i : ℤ)) := by
    rw [hClass,hDU,LineBundleClass.pullback_zpow]
    simp only [H,E,inv_zpow',neg_neg]
  let D₀ := Proj.twistingSheaf (grade k) (d : ℤ)
  let Q₀ := (Scheme.Modules.pullback β).obj D₀
  let K := originalFiniteProjectiveExceptionalWeight p m
  have he : ∃ e : Γ(Q,⊤) ≃ₗ[k] LinearMap.ker (BiranII.atSites m p (d+1)),
      ∀ σ : Γ(Q,⊤), (nativeIdealLineMultiplication K Q₀).app ⊤ σ =
        ((pullbackPushforwardAdjunction β).unit.app D₀).app ⊤
          (Proj.toTwistingSheaf (grade k) (rfl : (d : ℤ) = d) ⊤ (formsOfJetCoefficients d (e σ).val)) :=
    (show ReadAt (Y := originalPlane k) (Proj.toSpecCoeff (grade k))
      (fun j => originalPointX₀ (p j).1 (p j).2) D₀ m p d
      (fun c => Proj.toTwistingSheaf (grade k) (rfl : (d : ℤ) = d) ⊤
        (formsOfJetCoefficients d c)) from
      actual_original_finite_first_canonical_polynomial_readback p hp m d)
  obtain ⟨e,_⟩ := he
  rw [← hDClass]
  exact (betti_zero k L).trans e.finrank_eq

end
end BiranII.JointOrdinary
