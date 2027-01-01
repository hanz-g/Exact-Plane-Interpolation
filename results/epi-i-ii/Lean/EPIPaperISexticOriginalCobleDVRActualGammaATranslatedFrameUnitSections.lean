import EPIPaperISexticOriginalCobleDVRActualGammaATranslatedReferenceOrderedData
import EPIPaperISexticOriginalCobleDVRCanonicalEulerUnitCutGammaCoefficient
import EPIPaperISexticOriginalCobleDVRSecondGammaACommonCoefficient

/-! Every coefficient and the corrected residual equation of the
single actual chosen translated Euler-frame record transport to its very same
physical unit-cut affine; the native quotient iso is the specified ψ,
and further actual affine restrictions retain it. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees HomogeneousLocalization BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev C := originalCobleActualGammaATranslatedFiniteEulerChart K
private abbrev B := originalCobleActualGammaATranslatedFiniteEulerRing K (C K)
private abbrev ψ := originalCobleActualGammaATranslatedFiniteEulerCoeff K (C K)
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
private abbrev τ := originalCobleDVRReesAwayCoeff K (v K) (d K)
  (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev u₀ := originalCobleDVRReesAwayCoeff K (v K) (d K) (C K).t.val
private abbrev F₀ := originalCobleDVRReesAwayCoeff K (v K) (d K)
  ((MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)) (literalOriginalY0Equation K))
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
private abbrev cut (A : D K) := A.α*A.y

abbrev originalCobleDVRActualGammaATranslatedFrameUnitOpen (A : D K) :=
  originalCobleDVRCanonicalNativeGammaUnitAffineOpen K (v K) (C K).t (cut K A)
private abbrev U (A : D K) := originalCobleDVRActualGammaATranslatedFrameUnitOpen K A
private abbrev E (A : D K) := originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t (cut K A)
private abbrev J (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)

def originalCobleDVRActualGammaATranslatedFrameUnitSection (A : D K) : B K →+* Γ(Y K,(U K A).val) :=
  (E K A).hom.hom.comp (algebraMap (B K) (Localization.Away (cut K A)))

theorem originalCobleDVRActualGammaATranslatedFrameUnitSection_actual_residual (A : D K) :
    let s := originalCobleDVRActualGammaATranslatedFrameUnitSection K A
    s A.α * s (F₀ K) - (s (u₀ K))^2 * s (A.α*A.g+A.b*τ K) =
      originalCobleDVRSecondAffineTau K (v K) (U K A) * s (A.α*A.H-(u₀ K)^2*A.b) := by
  let s := originalCobleDVRActualGammaATranslatedFrameUnitSection K A
  let G := A.α*A.g+A.b*τ K
  let H := A.α*A.H-(u₀ K)^2*A.b
  have hτ : s (τ K) = originalCobleDVRSecondAffineTau K (v K) (U K A) :=
    originalCobleDVRCanonicalNativeGammaUnitOpen_actual_tau K (v K) (C K).t (cut K A)
  have hL : s (A.α*F₀ K-(u₀ K)^2*G) =
      s A.α*s (F₀ K)-(s (u₀ K))^2*s G :=
    (map_sub s _ _).trans (congrArg₂ (· - ·) (map_mul s _ _)
      ((map_mul s _ _).trans (congrArg (fun z => z*s G) (map_pow s _ _))))
  exact hL.symm.trans ((congrArg s A.corrected_residual).trans
    ((map_mul s _ _).trans (congrArg (fun z => z*s H) hτ)))

theorem originalCobleDVRActualGammaATranslatedFrameUnitSection_original_coefficient_iso (A : D K) :
    let s := originalCobleDVRActualGammaATranslatedFrameUnitSection K A
    ∃ e : OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A) ≃+* SrcA K,
      (∀ a : B K, e (Ideal.Quotient.mk (J K A) (s a))=ψ K a) ∧
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        originalCobleDVRSecondCenterAffineChart K (v K) (U K A) = originalCobleGammaConormalAChart K := by
  let C₀ := C K
  obtain ⟨hf,_,_⟩ := originalCobleDVRCanonicalFiniteEulerPair_localized_actual_center K (v K)
    C₀.s C₀.t C₀.ht C₀.hn C₀.hp A.g A.α A.b A.y A.kernel A.alpha A.param
  obtain ⟨e,he,hΓ⟩ := originalCobleDVRCanonicalEulerUnitCut_original_GammaA_coefficient_iso K (v K)
    C₀.s C₀.t C₀.ht C₀.hn C₀.hp (cut K A) hf
  refine ⟨e,?_,hΓ⟩
  intro a
  exact (he (algebraMap (B K) (Localization.Away (cut K A)) a)).trans
    (IsLocalization.Away.lift_eq (S := Localization.Away (cut K A)) (g := ψ K) (cut K A) hf a)

theorem originalCobleDVRActualGammaATranslatedFrameUnitSection_common_affine_coefficients
    (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :
    let s := originalCobleDVRActualGammaATranslatedFrameUnitSection K A
    let res := originalCobleDVRSecondAffineRestriction K (v K) hV
    let q := Ideal.Quotient.mk ((originalCobleDVRSecondCenter K (v K)).ideal V)
    ∃ r : SrcA K →+* OriginalCobleDVRSecondCentreAffineRing K (v K) V,
      Spec.map (CommRingCat.ofHom r) ≫ originalCobleGammaConormalAChart K =
        originalCobleDVRSecondCenterAffineChart K (v K) V ∧
      (∀ a : B K, q (res (s a))=r (ψ K a)) ∧
      q (res (s (u₀ K)))=r (originalCobleCoframePolyFiniteA K) ∧
      q (res (s A.y))=r (aChartT K) ∧
      q (res (s A.α))=(r (originalCobleCoframeFormFiniteA K))^6 := by
  obtain ⟨e,he,hΓ⟩ := originalCobleDVRActualGammaATranslatedFrameUnitSection_original_coefficient_iso K A
  let s := originalCobleDVRActualGammaATranslatedFrameUnitSection K A
  let r := originalCobleDVRSecondGammaACommonCoefficient K (v K) hV e
  have hr : Spec.map (CommRingCat.ofHom r) ≫ originalCobleGammaConormalAChart K =
      originalCobleDVRSecondCenterAffineChart K (v K) V :=
    originalCobleDVRSecondGammaACommonCoefficient_over_Gamma K (v K) hV e hΓ
  let res := originalCobleDVRSecondAffineRestriction K (v K) hV
  let q := Ideal.Quotient.mk ((originalCobleDVRSecondCenter K (v K)).ideal V)
  have hRead (a : B K) : q (res (s a))=r (ψ K a) :=
    originalCobleDVRSecondGammaACommonCoefficient_of_actual_section K (v K) hV e (s a) (ψ K a) (he a)
  exact ⟨r,hr,hRead,(hRead (u₀ K)).trans (congrArg r A.radius),
    (hRead A.y).trans (congrArg r A.param),
    (hRead A.α).trans ((congrArg r A.alpha).trans (map_pow r _ _))⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
