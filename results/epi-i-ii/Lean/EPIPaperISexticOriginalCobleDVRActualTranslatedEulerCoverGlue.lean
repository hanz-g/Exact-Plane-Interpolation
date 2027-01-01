import EPIPaperISexticOriginalCobleDVRActualGammaATranslatedWholeTauDenseAccess
import EPIPaperISexticOriginalCobleDVRSecondWPhysicalTranslatedAxisEuler
import EPIPaperISexticOriginalCobleDVRSecondEulerGammaOpenCover
import EPIPaperISexticOriginalCobleDVRSecondWDenseReferenceCompatibility

/-! The actual new shift-one family uses the already proved generic
physical Γ cover and the actual generic projective gluer. The single
remaining hypothesis is the genuine mixed reference overlap equality
for the NEW local projections (never an unshifted Euler map).
No new pairwise gluing hypothesis is needed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
private abbrev C := originalCobleDVRSecondEulerGammaOpenCover K (v K)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev H : (OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)).OpenCover :=
  (C K).pullback₂ (q K)
private abbrev ref : (C K).I₀ := Sum.inl ()

abbrev originalCobleDVRSecondTranslatedPhysicalAxisChosenProjection
    (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b) :=
  let read := originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b T
  originalCobleDVRSecondW_translatedAxisEulerProjection K (v K) T.r.U T.r.tτ T.r.tg T.R T.a
    (read (originalCobleDVRSecondTranslatedAxisEulerNumerator K b (1 : K)) *
      (↑(T.d⁻¹) : OriginalCobleDVRSecondCentreAffineRing K (v K) T.r.U))
    (read Polynomial.X) (read (Polynomial.C (1 : K))) b

def originalCobleDVRActualTranslatedEulerCoverLocalMap
    (A : D K) (Q : OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A)
    (i : (C K).I₀) : pullback ((C K).f i) (q K) ⟶ standardBinaryProj K :=
  match i with
  | Sum.inl _ => originalCobleDVRActualGammaATranslatedFiniteEulerProjection K A Q
  | Sum.inr T => originalCobleDVRSecondTranslatedPhysicalAxisChosenProjection K T.1 T.2

variable (A : D K) (Q : OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A)
private abbrev z := originalCobleDVRActualTranslatedEulerCoverLocalMap K A Q

/-- Precise remaining geometric gate on the actual shift-one family. -/
def OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement : Prop :=
  ∀ (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b),
    pullback.fst ((H K).f (ref K)) ((H K).f (Sum.inr ⟨b,T⟩))≫z K A Q (ref K)=
      pullback.snd ((H K).f (ref K)) ((H K).f (Sum.inr ⟨b,T⟩))≫z K A Q (Sum.inr ⟨b,T⟩)

theorem originalCobleDVRActualTranslatedEulerCoverLocalMap_reference
    (hm : OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement K A Q) (i : (C K).I₀) :
    pullback.fst ((H K).f (ref K)) ((H K).f i)≫z K A Q (ref K) =
      pullback.snd ((H K).f (ref K)) ((H K).f i)≫z K A Q i := by
  cases i with
  | inl u =>
    cases u
    let a : (H K).X (ref K) ⟶ OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K) := (H K).f (ref K)
    let _ : IsOpenImmersion a := Scheme.Cover.map_prop (P := @IsOpenImmersion) (H K) (ref K)
    have h : pullback.fst a a=pullback.snd a a := (cancel_mono a).mp pullback.condition
    exact congrArg (·≫z K A Q (ref K)) h
  | inr T =>
    exact hm T.1 T.2

theorem originalCobleDVRActualTranslatedEulerCoverLocalMap_pairwise
    (hm : OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement K A Q)
    (i j : (C K).I₀) :
    pullback.fst ((H K).f i) ((H K).f j)≫z K A Q i =
      pullback.snd ((H K).f i) ((H K).f j)≫z K A Q j := by
  let R : Scheme.{u} := (H K).X (ref K)
  let a₀ := (H K).f (ref K)
  let a₁ := (H K).f i
  let a₂ := (H K).f j
  let _ : IsOpenImmersion a₀ := Scheme.Cover.map_prop (P := @IsOpenImmersion) (H K) (ref K)
  let _ : IsOpenImmersion a₁ := Scheme.Cover.map_prop (P := @IsOpenImmersion) (H K) i
  let _ : IsOpenImmersion a₂ := Scheme.Cover.map_prop (P := @IsOpenImmersion) (H K) j
  have hN := originalCobleDVRActualGammaATranslatedWholeTauDenseAccess_nonempty K A Q
  let _ : Nonempty R := ⟨originalCobleDVRActualGammaATranslatedWholeTauDenseAccess K A Q (Classical.choice hN)⟩
  exact originalCobleDVRSecondW_reference_open_compatibility K (v K) a₀ a₁ a₂
    (z K A Q (ref K)) (z K A Q i) (z K A Q j)
    (originalCobleDVRActualTranslatedEulerCoverLocalMap_reference K A Q hm i)
    (originalCobleDVRActualTranslatedEulerCoverLocalMap_reference K A Q hm j)

theorem originalCobleDVRActualTranslatedEulerCoverLocalMap_cartesian (i : (C K).I₀) :
    IsPullback (pullback.fst ((C K).f i) (q K)) (z K A Q i)
      ((C K).f i≫originalCobleDVRSecondEulerGammaToK K (v K)) (standardBinaryProjection K) := by
  cases i with
  | inl u =>
    exact (originalCobleDVRActualGammaATranslatedFiniteEulerProjection_cartesian K A Q).flip
  | inr T =>
    have h := originalCobleDVRSecondW_translatedAxisEulerProjection_cartesian K (v K)
      T.2.r.U T.2.r.tτ T.2.r.tg T.2.R T.2.a
      ((originalCobleDVRSecondPhysicalAxisChosenRead K (v K) T.1 T.2)
        (originalCobleDVRSecondTranslatedAxisEulerNumerator K T.1 (1 : K)) *
        (↑(T.2.d⁻¹) : OriginalCobleDVRSecondCentreAffineRing K (v K) T.2.r.U))
      ((originalCobleDVRSecondPhysicalAxisChosenRead K (v K) T.1 T.2) Polynomial.X)
      ((originalCobleDVRSecondPhysicalAxisChosenRead K (v K) T.1 T.2) (Polynomial.C (1 : K))) T.1
    have he : originalCobleDVRSecondCentreActualToK K (v K) T.2.r.U =
        originalCobleDVRSecondCenterAffineChart K (v K) T.2.r.U≫originalCobleDVRSecondEulerGammaToK K (v K) :=
      originalCobleDVRSecondCentreActualToK_from_original_first K (v K) T.2.r.U
    exact (congrArg (fun r => IsPullback (pullback.fst ((C K).f (Sum.inr T)) (q K))
      (z K A Q (Sum.inr T)) r (standardBinaryProjection K)) he).mp h.flip

def originalCobleDVRActualTranslatedEulerProjection
    (hm : OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement K A Q) :
    OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K) ⟶ standardBinaryProj K :=
  originalCobleDVRSecondW_glueActualEulerProjection K (v K) (C K) (z K A Q)
    (originalCobleDVRActualTranslatedEulerCoverLocalMap_pairwise K A Q hm)

theorem originalCobleDVRActualTranslatedEulerProjection_local
    (hm : OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement K A Q) (i : (C K).I₀) :
    pullback.snd ((C K).f i) (q K)≫originalCobleDVRActualTranslatedEulerProjection K A Q hm =
      z K A Q i :=
  originalCobleDVRSecondW_glueActualEulerProjection_local K (v K) (C K) (z K A Q)
    (originalCobleDVRActualTranslatedEulerCoverLocalMap_pairwise K A Q hm) i

theorem originalCobleDVRActualTranslatedEulerProjection_cartesian
    (hm : OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement K A Q) :
    IsPullback (q K) (originalCobleDVRActualTranslatedEulerProjection K A Q hm)
      (originalCobleDVRSecondEulerGammaToK K (v K)) (standardBinaryProjection K) :=
  originalCobleDVRSecondW_glueActualEulerProjection_cartesian K (v K) (C K) (z K A Q)
    (originalCobleDVRActualTranslatedEulerCoverLocalMap_pairwise K A Q hm)
    (originalCobleDVRActualTranslatedEulerCoverLocalMap_cartesian K A Q)

end EPIPaperISexticProj.E0AlgebraicSpecialization
