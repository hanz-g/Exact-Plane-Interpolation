import EPIPaperISexticOriginalCobleDVRActualGammaAChosenTranslatedEulerFrame
import EPIPaperISexticOriginalCobleDVRCanonicalFiniteEulerActualSecondPair
import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitAffineGammaIso
import EPIPaperISexticOriginalCobleDVRSecondWOrderedBinaryReadback

/-! One actual translated Γ_A frame, chosen corrected finite pair
and specified native quotient chart. The generic canonical pair
theorem also produces an unshifted auxiliary reciprocal pair;
that auxiliary pair is intentionally discarded and is NOT used
as a translated reciprocal frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev A (U : (Y K).affineOpens) := Γ(Y K,U.val)
private abbrev C := originalCobleActualGammaATranslatedFiniteEulerChart K
private abbrev B := originalCobleActualGammaATranslatedFiniteEulerRing K (C K)
private abbrev ψ := originalCobleActualGammaATranslatedFiniteEulerCoeff K (C K)
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
private abbrev τ := originalCobleDVRReesAwayCoeff K (v K) (d K)
  (MvPolynomial.C (PowerSeries.X : PowerSeries K))


private abbrev u₀ := originalCobleDVRReesAwayCoeff K (v K) (d K) (C K).t.val
private abbrev F₀ := originalCobleDVRReesAwayCoeff K (v K) (d K)
  ((MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)) (literalOriginalY0Equation K))

/-- One actual frame retains the residual and the same native lifted y. -/
structure OriginalCobleDVRActualGammaATranslatedEulerFrameData where
  g : B K
  H : B K
  α : B K
  b : B K
  y : B K
  kernel : (ψ K).ker = Ideal.span (insert (τ K) (Set.singleton g))
  regular : ∀ z : B K, g*z ∈ Ideal.span (Set.singleton (τ K)) → z ∈ Ideal.span (Set.singleton (τ K))
  residual : F₀ K-(u₀ K)^2*g=τ K*H
  radius : ψ K (u₀ K)=originalCobleCoframePolyFiniteA K
  alpha : ψ K α=(originalCobleCoframeFormFiniteA K)^6
  param : ψ K y=aChartT K
  corrected_mem : α*g+b*τ K ∈ (ψ K).ker
  corrected_residual : α*F₀ K-(u₀ K)^2*(α*g+b*τ K)=τ K*(α*H-(u₀ K)^2*b)
  rational : literalRatPointSource K (ψ K (α*H-(u₀ K)^2*b)) =
    (literalRatPointSource K (originalCobleCoframePolyFiniteA K))^2*originalCobleActualTranslatedEulerThreePoleRational K (1 : K)

theorem originalCobleDVRActualGammaATranslatedEulerFrameData_nonempty :
    Nonempty (OriginalCobleDVRActualGammaATranslatedEulerFrameData K) := by
  let C₀ := C K
  have hs : Function.Surjective (ψ K) :=
    (originalCobleConductorReesChartRingHom_surjective K C₀.s C₀.hn C₀.hp).comp
      (originalCobleDVRCanonicalNativeChartReduction_surj K (v K) C₀.s C₀.t C₀.ht)
  obtain ⟨g,H,α,b,hI,hReg,hF,hu,hα,hMem,hE,hR⟩ :=
    originalCobleActualGammaA_chosen_translated_finite_Euler_frame K
  obtain ⟨y,hy⟩ := hs (aChartT K)
  exact ⟨⟨g,H,α,b,y,hI,hReg,hF,hu,hα,hy,hMem,hE,hR⟩⟩

def originalCobleDVRActualGammaATranslatedEulerFrameData : OriginalCobleDVRActualGammaATranslatedEulerFrameData K :=
  Classical.choice (originalCobleDVRActualGammaATranslatedEulerFrameData_nonempty K)

theorem originalCobleDVRActualGammaA_translated_reference_pair_for_frame
    (D : OriginalCobleDVRActualGammaATranslatedEulerFrameData K) :
    let g := D.g
    let α := D.α
    let b := D.b
    let y := D.y
    let f := α*y
    let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K (v K) (C K).t f
    let l : B K →+* Localization.Away f := algebraMap (B K) (Localization.Away f)
    let E := (originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t f).hom.hom
    let G := l (α*g + b*τ K)
    ∃ r₀ : OriginalCobleDVRSecondCentralPairIndex K (v K),
      ∃ h₀ : r₀.U=U,
        cast (congrArg (fun U : (Y K).affineOpens => (A K U : Type u)) h₀) r₀.tg.val = E G ∧
        ∃ e : Spec (CommRingCat.of (SrcA K)) ≅ Spec
            (CommRingCat.of (OriginalCobleDVRSecondCentreAffineRing K (v K) U)),
          e.hom ≫ originalCobleDVRSecondCenterAffineChart K (v K) U =
            originalCobleGammaConormalAChart K := by

  let C₀ := C K
  obtain ⟨hf,r₀,_,h₀,_,h₀',_⟩ :=
    originalCobleDVRCanonicalFiniteEuler_actual_second_pair_indices K (v K) C₀.s C₀.t
      C₀.ht C₀.hn C₀.hp D.g D.α D.b D.y D.kernel D.regular D.alpha D.param
  obtain ⟨e,he⟩ := originalCobleDVRCanonicalNativeGammaUnitAffineChart_over_original_GammaA K (v K)
    C₀.s C₀.t C₀.ht C₀.hn C₀.hp (D.α*D.y) hf
  exact ⟨r₀,h₀,h₀',e,he⟩

open EPIPaperI.CobleSecondBlowupChart

private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
private abbrev f (A : D K) := A.α*A.y
private abbrev U (A : D K) := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K (v K) (C K).t (f K A)
private abbrev l (A : D K) : B K →+* Localization.Away (f K A) := algebraMap _ _
private abbrev E (A : D K) := (originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t (f K A)).hom.hom
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)


structure OriginalCobleDVRActualGammaATranslatedReferenceOrderedData (A : D K) where
  t : actualReesIndex (I K A)
  s : actualReesIndex (I K A)
  ht : t.val=originalCobleDVRSecondAffineTau K (v K) (U K A)
  hs : s.val=E K A (l K A (A.α*A.g+A.b*τ K))
  domain : IsDomain Γ(Y K,(U K A).val)
  pair : I K A=Ideal.span (insert t.val (Set.singleton s.val))
  g_regular : ∀ z : Γ(Y K,(U K A).val),
    s.val*z∈Ideal.span (Set.singleton t.val)→z∈Ideal.span (Set.singleton t.val)
  tau_regular : ∀ z : Γ(Y K,(U K A).val),
    t.val*z∈Ideal.span (Set.singleton s.val)→z∈Ideal.span (Set.singleton s.val)
  R : OriginalCobleDVRSecondWOrderedBinaryReadback K (v K) (U K A) t s
  e : Spec (CommRingCat.of (SrcA K)) ≅
    Spec (CommRingCat.of (OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)))
  he : e.hom≫originalCobleDVRSecondCenterAffineChart K (v K) (U K A)=originalCobleGammaConormalAChart K

private theorem translated_ordered_pair_eq_affine
    (r : OriginalCobleDVRSecondCentralPairIndex K (v K)) (W : (Y K).affineOpens)
    (h : r.U=W) (G : Γ(Y K,W.val))
    (hG : cast (congrArg (fun V : (Y K).affineOpens => (Γ(Y K,V.val) : Type u)) h) r.tg.val=G) :
    ∃ t s : actualReesIndex ((originalCobleDVRSecondCenter K (v K)).ideal W),
      t.val=originalCobleDVRSecondAffineTau K (v K) W ∧ s.val=G ∧
      IsDomain Γ(Y K,W.val) ∧
      (originalCobleDVRSecondCenter K (v K)).ideal W=Ideal.span (insert t.val (Set.singleton s.val)) ∧
      (∀ z : Γ(Y K,W.val),s.val*z∈Ideal.span (Set.singleton t.val)→z∈Ideal.span (Set.singleton t.val)) ∧
      (∀ z : Γ(Y K,W.val),t.val*z∈Ideal.span (Set.singleton s.val)→z∈Ideal.span (Set.singleton s.val)) ∧
      Nonempty (OriginalCobleDVRSecondWOrderedBinaryReadback K (v K) W t s) := by
  subst W
  exact ⟨r.tτ,r.tg,r.tau_eq,hG,r.domain,r.pair,r.g_regular,r.tau_regular,
    originalCobleDVRSecondGlobalW_ordered_binary_original_chart K (v K) r.U r.domain r.tτ r.tg
      r.pair r.g_regular r.tau_regular⟩

theorem originalCobleDVRActualGammaATranslatedReferenceOrderedData_nonempty (A : D K) :
    Nonempty (OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A) := by
  obtain ⟨r,hr,hG,e,he⟩ := originalCobleDVRActualGammaA_translated_reference_pair_for_frame K A
  obtain ⟨t,s,ht,hs,hD,hI,hg,hτ,⟨R⟩⟩ := translated_ordered_pair_eq_affine K r (U K A) hr
    (E K A (l K A (A.α*A.g+A.b*τ K))) hG
  exact ⟨⟨t,s,ht,hs,hD,hI,hg,hτ,R,e,he⟩⟩

def originalCobleDVRActualGammaATranslatedReferenceOrderedData (A : D K) :
    OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A :=
  Classical.choice (originalCobleDVRActualGammaATranslatedReferenceOrderedData_nonempty K A)

def originalCobleDVRActualGammaATranslatedReferenceCentralPair (A : D K)
    (Q : OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A) :
    OriginalCobleDVRSecondCentralPairIndex K (v K) :=
  ⟨U K A,Q.t,Q.s,Q.domain,Q.ht,Q.pair,Q.g_regular,Q.tau_regular⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
