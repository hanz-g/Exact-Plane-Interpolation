import BiranIINativeRuledTotalTransformEuler
import BiranIIActualOriginalMarkedStageCanonicalClass

/-! The actual simultaneous Euler/canonical induction step for a
native ruled marked tower. The prior actual Euler input includes
the genuine smooth, proper, integral, projective hypotheses
needed by the independently verified original marked stage
canonical formula. New exceptional classes in both conclusions
are obtained from the very same actual Cartier ideals on the
same marked blowup. There is no assumed canonical step law. -/
namespace BiranII.NativeRuledEulerCanonicalStep
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRuledTotalTransformEuler BiranII.JointOrdinary
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

def NativeRuledEulerCanonicalInput (k : Type u) [Field k] (h : ℕ)
    {X : Scheme.{u}} (π : X ⟶ Spec (.of k)) {r : ℕ}
    (S F : LineBundleClass X) (E : Fin r → LineBundleClass X) : Prop :=
  NativeRuledTotalEulerInput k h π S F E ∧
    (let _ : X.Over (Spec (.of k)) := ⟨π⟩
     ∃ sm : SmoothOfRelativeDimension 2 π,
       let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := sm
       mk (X.canonicalBundle k 2) = S^(-2 : ℤ)*F^(-((h : ℤ)+2))*∏ i,E i)

theorem actual_native_ruled_marked_stage_extend_euler_canonical
    {k : Type u} [Field k] (h : ℕ) {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) {r : ℕ}
    (S F : LineBundleClass Y) (E : Fin r → LineBundleClass Y)
    (hPrior : NativeRuledEulerCanonicalInput k h π S F E)
    {t : ℕ} (m : Fin t → (Spec (.of k) ⟶ Y))
    (hm : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    ∃ hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier,
      NativeRuledEulerCanonicalInput k h (β ≫ π)
        (LineBundleClass.pullback β S) (LineBundleClass.pullback β F)
        (Fin.addCases (fun i => LineBundleClass.pullback β (E i))
          (fun j => (mk (hCart j).toInvertibleSheaf)⁻¹)) := by
  classical
  intro I β
  let X := I.blowup
  let _ : Y.Over (Spec (.of k)) := ⟨π⟩
  let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
  unfold NativeRuledEulerCanonicalInput at hPrior
  obtain ⟨hEuler,smY,hKY⟩ := hPrior
  have hGeom := hEuler
  unfold NativeRuledTotalEulerInput at hGeom
  obtain ⟨hInt,hProper,_hSmooth,hProj,_⟩ := hGeom
  let _ : IsIntegral Y := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := smY
  let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) := smY
  let smX : SmoothOfRelativeDimension 2 (β ≫ π) := smooth_marks π m hm distinct
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := smX
  obtain ⟨hCart,hNewEuler⟩ :=
    actual_native_ruled_marked_stage_extend_euler h π S F E hEuler m hm distinct
  obtain ⟨hCart',hKX⟩ :=
    actual_original_marked_stage_canonical_class π hProj m hm distinct
  have hEqCart : hCart' = hCart := Subsingleton.elim _ _
  subst hCart'
  let A (j : Fin t) : LineBundleClass X := (mk (hCart j).toInvertibleSheaf)⁻¹
  let S' : LineBundleClass X := LineBundleClass.pullback β S
  let F' : LineBundleClass X := LineBundleClass.pullback β F
  let E' : Fin (r+t) → LineBundleClass X :=
    Fin.addCases (fun i => LineBundleClass.pullback β (E i)) A
  have hPullProd : LineBundleClass.pullback β (∏ i,E i) =
      ∏ i,LineBundleClass.pullback β (E i) :=
    map_prod (LineBundleClass.pullbackHom β) E Finset.univ
  have hPull : LineBundleClass.pullback β (S^(-2 : ℤ)*F^(-((h : ℤ)+2))*∏ i,E i) =
      S'^(-2 : ℤ)*F'^(-((h : ℤ)+2))*∏ i,LineBundleClass.pullback β (E i) := by
    rw [LineBundleClass.pullback_mul,LineBundleClass.pullback_mul,
      LineBundleClass.pullback_zpow,LineBundleClass.pullback_zpow,hPullProd]
  have hKY' : mk (Y.canonicalBundle k 2) =
      S^(-2 : ℤ)*F^(-((h : ℤ)+2))*∏ i,E i := hKY
  refine ⟨hCart,?_⟩
  change NativeRuledEulerCanonicalInput k h (β ≫ π) S' F' E'
  unfold NativeRuledEulerCanonicalInput
  refine ⟨hNewEuler,smX,?_⟩
  change mk (X.canonicalBundle k 2) = S'^(-2 : ℤ)*F'^(-((h : ℤ)+2))*∏ i,E' i
  calc
    mk (X.canonicalBundle k 2) =
        LineBundleClass.pullback β (mk (Y.canonicalBundle k 2))*∏ j,A j := hKX
    _ = LineBundleClass.pullback β (S^(-2 : ℤ)*F^(-((h : ℤ)+2))*∏ i,E i)*∏ j,A j :=
      congrArg (fun V => LineBundleClass.pullback β V * ∏ j,A j) hKY'
    _ = (S'^(-2 : ℤ)*F'^(-((h : ℤ)+2))*∏ i,LineBundleClass.pullback β (E i))*∏ j,A j :=
      congrArg (fun V => V * ∏ j,A j) hPull
    _ = _ := by
      rw [Fin.prod_univ_add]
      simp only [E',Fin.addCases_left,Fin.addCases_right]
      ac_rfl

end
end BiranII.NativeRuledEulerCanonicalStep
