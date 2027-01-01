import BiranIIOriginalFiniteFirstCanonicalPolynomialReadback
import EPIActualPolynomialPlaneOrdinaryJoint
import EPICobleOneVeryGeneralMarkedConfigurationAllPlaneSystems

/-! The existing actual universal-rank very general marked roster,
read back on the literal official Fin3 blowup and its original
canonical weighted line, rather than the Option(Fin2) strict Rees
model. The same chosen ordered ordinary configuration serves every
weight and degree. No rank proof or very general avoidance is repeated. -/
namespace BiranII.OriginalFiniteFin3OrdinaryVeryGeneralHZero
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII
open BiranII.OriginalFiniteFirstCanonicalPolynomialReadback
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.NativeIdealLineMultiplication
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems
open EPI.CobleVeryGeneralSystems EPI.CobleOneVeryGeneralMarkedConfiguration
open EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

/-- All original lines occupy the literal same official Fin3 marked
blowup, without a choice of a new surface as the weights vary. -/
def ActualFin3AllSystems {k : Type u} [Field k] {ι : Type v} [Fintype ι]
    (p : ι → k × k) : Prop :=
  let Y := (originalFiniteProjectiveCenter p).blowup
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨(originalFiniteProjectiveCenter p).blowupToBase ≫ Proj.toSpecCoeff (grade k)⟩
  ∀ (n : ι → ℕ) (D : ℕ),
    let Q := originalFiniteProjectiveWeightedLine p n (D : ℤ)
    Nonempty (Γ(Q,⊤) ≃ₗ[k] LinearMap.ker (atSites n p (D+1))) ∧
    Module.Finite k Γ(Q,⊤) ∧ Module.finrank k Γ(Q,⊤) = genericDim n (D+1) ∧
    (genericExact k n (D+1) → Module.finrank k Γ(Q,⊤) = tri (D+1) - jetLength n)

theorem actual_original_Fin3_all_systems_of_universal_roster
    {k : Type u} [Field k] {ι : Type v} [Fintype ι]
    (p : ι → k × k) (hp : Function.Injective p)
    (h : ∀ (n : ι → ℕ) (D : ℕ), planeDim n p D = genericDim n D) :
    ActualFin3AllSystems p := by
  unfold ActualFin3AllSystems
  intro Y ov n D Q
  let _ : Y.Over (Spec (CommRingCat.of k)) := ov
  let β := (originalFiniteProjectiveCenter p).blowupToBase
  let H := originalFiniteProjectiveExceptionalWeight p n
  let D₀ := Proj.twistingSheaf (grade k) (D : ℤ)
  let Q₀ := (Scheme.Modules.pullback β).obj D₀
  have he : ∃ E : Γ(Q,⊤) ≃ₗ[k] LinearMap.ker (atSites n p (D+1)),
      ∀ σ : Γ(Q,⊤), (nativeIdealLineMultiplication H Q₀).app ⊤ σ =
        ((pullbackPushforwardAdjunction β).unit.app D₀).app ⊤
          (Proj.toTwistingSheaf (grade k) (rfl : (D : ℤ) = D) ⊤ (formsOfJetCoefficients D (E σ).val)) :=
    (show ReadAt (Y := originalPlane k) (Proj.toSpecCoeff (grade k))
      (fun j => originalPointX₀ (p j).1 (p j).2) D₀ n p D
      (fun c => Proj.toTwistingSheaf (grade k) (rfl : (D : ℤ) = D) ⊤
        (formsOfJetCoefficients D c)) from
      actual_original_finite_first_canonical_polynomial_readback p hp n D)
  obtain ⟨E',_⟩ := he
  have hR : Module.finrank k Γ(Q,⊤) = planeDim n p (D+1) := E'.finrank_eq
  refine ⟨⟨E'⟩,(actual_original_finite_projective_weighted_line_frames_and_finite p hp n (D : ℤ)).2,
    hR.trans (h n (D+1)),?_⟩
  intro hExact
  exact hR.trans (exact_on_universal_roster p (h n (D+1)) hExact)

/-- The original A countable exceptional family, with its actual dense
scheme locus, now gives Fin3 native H0 of all lines on the same
ordinary marked surface, over every extension field and every tuple
meeting the original tests. -/
theorem actual_original_Fin3_very_general_all_systems
    (k : Type u) [Field k] [CharZero k] (ι : Type v) [Fintype ι] :
    ∃ f : SystemIndex ι → GenericMarkRing k (ι := ι),
      (∀ j, f j ≠ 0) ∧
      Dense {x : PrimeSpectrum (GenericMarkRing k (ι := ι)) |
        ∀ j, x ∈ PrimeSpectrum.basicOpen (f j)} ∧
      ∀ (L : Type u) [Field L] (e : k →+* L) (p : ι → L × L),
        (∀ j, MvPolynomial.eval₂Hom e (components p) (f j) ≠ 0) →
        Function.Injective (fun i => (p i).1) ∧ Function.Injective p ∧
          ActualFin3AllSystems p := by
  obtain ⟨f,hf,h⟩ := marked_systems_exceptional_family k ι
  refine ⟨f,hf,dense_simultaneous_locus f hf,?_⟩
  intro L _ e p hp
  obtain ⟨hx,hp',hm⟩ := h L e p hp
  exact ⟨hx,hp',actual_original_Fin3_all_systems_of_universal_roster p hp'
    (fun n D => (hm n D).trans (planeDim_universal_eq_genericDim k n D))⟩

/-- In particular over an uncountable ground field a single literal
ordinary Fin3 marked surface realizes every generic exact conclusion
of the original polynomial interpolation theorem. -/
theorem exists_one_actual_original_Fin3_very_general_all_systems
    (k : Type u) [Field k] [CharZero k] [Uncountable k] {ι : Type v} [Fintype ι] :
    ∃ p : ι → k × k, Function.Injective (fun i => (p i).1) ∧
      Function.Injective p ∧ ActualFin3AllSystems p := by
  obtain ⟨p,hx,hp,h⟩ := exists_one_distinct_marked_configuration_realizing_all_universal_planeDim k
    (ι := ι)
  exact ⟨p,hx,hp,actual_original_Fin3_all_systems_of_universal_roster p hp
    (fun n D => (h n D).trans (planeDim_universal_eq_genericDim k n D))⟩

end
end BiranII.OriginalFiniteFin3OrdinaryVeryGeneralHZero
