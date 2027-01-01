import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalar
import EPIPaperISexticOriginalCobleActualWOldGammaToSignedAmbientGenerator
import EPIActualNativePulledSignedDegreeCast

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualNativeRegularProductPullback EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
namespace Stage11SignedNative
abbrev v := originalCobleDVRActualEulerCechArc K
abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
abbrev U₀ (A : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A)
abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
abbrev i := originalCobleDVRSecondCentralToGlobal K (v K)
abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
abbrev g := originalCobleDVRSecondGlobalWToGamma K (v K)
abbrev a := originalCobleActualStrictTransformInclusion K
abbrev b := originalCobleDVRSecondWToBinaryGamma K (v K)
abbrev V (A : D K) := a K ⁻¹ᵁ (U₀ K A).val
abbrev V' (A : D K) := originalCobleActualGammaABinaryPhysicalOpen K A
abbrev M (d q : ℕ) := originalCobleDVRFirstMarkedPlaneTwist K (v K) d (2*q)
abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
abbrev p₀ := originalCobleGluedOldProjection K
abbrev X₀ := Proj.basicOpen (planeGrade K) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K)
abbrev n (d q : ℕ) : ℤ := ((6*d : ℕ) : ℤ) - ((40*q : ℕ) : ℤ)
abbrev L (d q : ℕ) := originalCobleGammaP20SourceTwist K d (2*q)
abbrev L' (d q : ℕ) := Proj.twistingSheaf (grade K) (n d q)

abbrev N (d q : ℕ) := product ((originalCobleOldExceptionalIdeal K)^(2*q)) (originalCobleOldActualPulledTwist K d)
abbrev S (d q : ℕ) := (pullback (w K)).obj
  ((pullback (i K)).obj (originalCobleDVRSecondExtendingAmbient K (v K) d q))
abbrev G (d q : ℕ) := (pullback (g K)).obj ((pullback (a K)).obj (N K d q))
abbrev Z (d q : ℕ) := (pullback (b K)).obj (L K d q)
abbrev Z' (d q : ℕ) := (pullback (b K)).obj (L' K d q)

abbrev firstGen (A : D K) (d q : ℕ)
    (U₁ : (OriginalCobleDVRSecondGlobalRees K (v K)).Opens)
    (U₂ : (OriginalCobleDVRSecondCentralFibre K (v K)).Opens)
    (T : (W K).Opens)
    (hu₁ : U₁ ≤ p K ⁻¹ᵁ (U K A).val) (hu₂ : U₂ ≤ i K ⁻¹ᵁ U₁) (hu₃ : T ≤ w K ⁻¹ᵁ U₂) :
    Γ(S K d q,T) :=
  actualNativePullSectionLE (w K) ((pullback (i K)).obj ((pullback (p K)).obj (M K d q))) U₂ T hu₃
    (actualNativePullSectionLE (i K) ((pullback (p K)).obj (M K d q)) U₁ U₂ hu₂
      (actualNativePullSectionLE (p K) (M K d q) (U K A).val U₁ hu₁
        (originalCobleActualGammaAFirstProductGeneratorSection K A d q)))

abbrev oldGen (A : D K) (hV : (U₀ K A).val ≤ p₀ K ⁻¹ᵁ X₀ K) (d q : ℕ)
    (T : (W K).Opens) (hT : T ≤ g K ⁻¹ᵁ V K A) : Γ(G K d q,T) :=
  actualNativePullSectionLE (g K) ((pullback (a K)).obj (N K d q)) (V K A) T hT
    (actualNativePullSectionLE (a K) (N K d q) (U₀ K A).val (V K A) le_rfl
      (originalCobleActualGammaAOldProductGeneratorSection K A hV d q))

abbrev ell (d : ℕ) (T : (W K).Opens) : Γ(W K,T) :=
  (originalCobleSecondWToK K (v K)).appLE ⊤ T le_top
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (originalCobleActualPlaneCutXzeroScalar K d))

abbrev zLe (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K) :=
  original_Coble_actual_GammaA_binary_physical_open_le_Z K A e he

abbrev gammaH (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K) :=
  (Proj (grade K)).presheaf.map (homOfLE (zLe K A e he)).op (originalCobleGammaFormA_Z_section K)

abbrev binaryScalar (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (d : ℕ) (T : (W K).Opens) (hT' : T ≤ b K ⁻¹ᵁ V' K A) : Γ(W K,T) :=
  (b K).appLE (V' K A) T hT' (gammaH K A e he ^ d)

abbrev binaryGen (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (d q : ℕ) (T : (W K).Opens) (hT' : T ≤ b K ⁻¹ᵁ V' K A) : Γ(Z K d q,T) :=
  actualNativePullSectionLE (b K) (L K d q) (V' K A) T hT'
    (Proj.twistingSheaf.epiThinChartGenerator (originalCobleGammaP20InDegree d (2*q))
      (coordZ K) (coordZ_grade K) (V' K A) (zLe K A e he))

abbrev signedGen (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (d q : ℕ) (T : (W K).Opens) (hT' : T ≤ b K ⁻¹ᵁ V' K A) : Γ(Z' K d q,T) :=
  actualNativePullSectionLE (b K) (L' K d q) (V' K A) T hT'
    (Proj.twistingSheaf.epiThinChartGenerator (n d q)
      (coordZ K) (coordZ_grade K) (V' K A) (zLe K A e he))

abbrev fromGamma (d q : ℕ) : S K d q ≅ G K d q :=
  originalCobleDVRSecondWAmbientIso_from_Gamma K (v K) d q
abbrev rawIso (d q : ℕ) : G K d q ≅ Z K d q :=
  originalCobleActualWOldGammaToSignedAmbientRawIso K d q

theorem native_map_two_scalars
    {X : Scheme.{u}} {P Q : X.Modules} (f : P ⟶ Q) (T : X.Opens)
    (c k : Γ(X,T)) {x r : Γ(P,T)} {z : Γ(Q,T)}
    (hx : x = c • r) (hr : f.app T r = k • z) :
    f.app T x = (c*k) • z :=
  (congrArg (f.app T).hom hx).trans
    ((f.app_smul c r).trans ((congrArg (c • ·) hr).trans (smul_smul c k z)))

theorem native_map_scalar_value
    {X : Scheme.{u}} {P Q : X.Modules} (f : P ⟶ Q) (T : X.Opens)
    (c : Γ(X,T)) {r : Γ(P,T)} {z : Γ(Q,T)}
    (hr : f.app T r = z) : f.app T (c • r) = c • z :=
  (f.app_smul c r).trans (congrArg (c • ·) hr)

end Stage11SignedNative
open Stage11SignedNative

def originalCobleActualWAmbientDegreeCastIso (d q : ℕ) :
    (pullback (b K)).obj (L K d q) ≅ (pullback (b K)).obj (L' K d q) :=
  (pullback (b K)).mapIso (eqToIso (congrArg (Proj.twistingSheaf (grade K))
    (originalCobleDVRSecondWAmbientSignedDegree d q)))

theorem original_Coble_actual_W_signed_ambient_iso_split (d q : ℕ) :
    originalCobleDVRSecondWNativeAmbientSignedIso K (v K) d q =
      originalCobleDVRSecondWAmbientIso_from_Gamma K (v K) d q ≪≫
        originalCobleActualWOldGammaToSignedAmbientRawIso K d q ≪≫
          originalCobleActualWAmbientDegreeCastIso K d q := by
  apply Iso.ext
  simp only [originalCobleDVRSecondWNativeAmbientSignedIso,originalCobleDVRSecondWNativeAmbientBinaryIso,
    originalCobleActualWOldGammaToSignedAmbientRawIso,originalCobleActualWAmbientDegreeCastIso,
    Iso.trans_hom,Functor.mapIso_hom,Functor.map_comp,Category.assoc]


end EPIPaperISexticProj.E0AlgebraicSpecialization
