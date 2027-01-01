import BiranIIActualOriginalDisjointOuterMarkedIdeals
import BiranIIActualNativeMatchedTotalMarkedCartierClasses
import BiranIIOriginalFiniteTwoStageSignedPicardIntersection
import EPIPaperIOriginalLabelledPointDisjointness
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! Corollary 4.7: identify the actual outer blowup at the retained
points and the supplied attaching points with the single combined
ordinary marked blowup. The label equivalence only reindexes the
same actual coordinates; the unique off-centre lift identifies the
supplied attaching marks. All signed Picard classes are compared on
this one isomorphism. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.OriginalLabelledPointDisjointness
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w
attribute [local instance 2100] Field.toCommRing
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_disjoint_outer_marked_signed_classes
    {k : Type u} [Field k]
    {A : Type v} [Fintype A] {B : Type w} [Fintype B] {s : ℕ}
    (p : A ⊕ B → k × k) (hp : Function.Injective p) (σ : A ⊕ B ≃ Fin s) :
    let p₀ : A → k × k := fun i => p (.inl i)
    let pF : Fin s → k × k := p ∘ σ.symm
    let I := originalFiniteProjectiveCenter p₀
    let P := originalFiniteProjectiveCenter pF
    ∀ (q : B → (Spec (.of k) ⟶ I.blowup))
      (_hq : ∀ j, q j ≫ I.blowupToBase = originalPointX₀ (p (.inr j)).1 (p (.inr j)).2)
      (hCart₁ : ∀ i, ((originalPointX₀ (p₀ i).1 (p₀ i).2).ker.comap
        I.blowupToBase).IsEffectiveCartier)
      (hCartP : ∀ t, ((originalPointX₀ (pF t).1 (pF t).2).ker.comap
        P.blowupToBase).IsEffectiveCartier),
      let L : I.blowup.IdealSheafData := ⨅ j, (q j).ker
      ∀ (hCart₂ : ∀ j, ((q j).ker.comap L.blowupToBase).IsEffectiveCartier),
        ∃ e : L.blowup ≅ P.blowup,
          e.hom ≫ P.blowupToBase = L.blowupToBase ≫ I.blowupToBase ∧
          ∀ (d : ℤ) (a : A → ℤ) (b : B → ℤ),
            LineBundleClass.pullback e.hom
              (LineBundleClass.pullback P.blowupToBase (originalPlaneHyperplaneClass k)^d *
                ∏ t, mk (hCartP t).toInvertibleSheaf ^ (Sum.elim a b (σ.symm t))) =
              originalFiniteTwoStageSignedClass p₀ q hCart₁ hCart₂ d a b := by
  classical
  intro p₀ pF I P q hq hCart₁ hCartP L hCart₂
  obtain ⟨e,he,hOld,hNew⟩ :=
    actual_original_disjoint_outer_marked_ideals p hp σ q hq
  let W₁ (i : A) : I.blowup.IdealSheafData :=
    (originalPointX₀ (p₀ i).1 (p₀ i).2).ker.comap I.blowupToBase
  let W₂ (j : B) : L.blowup.IdealSheafData := (q j).ker.comap L.blowupToBase
  let W (t : Fin s) : P.blowup.IdealSheafData :=
    (originalPointX₀ (pF t).1 (pF t).2).ker.comap P.blowupToBase
  have hO (i : A) : (W (σ (.inl i))).comap e.hom = (W₁ i).comap L.blowupToBase :=
    hOld i
  have hN (j : B) : (W (σ (.inr j))).comap e.hom = W₂ j := hNew j
  refine ⟨e,he,?_⟩
  intro d a b
  unfold originalFiniteTwoStageSignedClass
  exact actual_native_matched_total_marked_cartier_classes
    (S := originalPlane k) (Y := I.blowup) (Z := P.blowup)
    I.blowupToBase L P.blowupToBase e he σ W₁ W₂ W hCart₁ hCart₂ hCartP hO hN
    (originalPlaneHyperplaneClass k) d a b

end
end BiranII.JointOrdinary
