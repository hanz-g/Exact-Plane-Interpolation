import EPIPaperISexticOriginalCobleDVRSecondEulerMixedOverlap
import EPIPaperISexticOriginalCobleDVRSecondEulerGammaOpenCover
import EPIPaperISexticOriginalCobleDVRSecondWDenseReferenceCompatibility
import EPIPaperISexticOriginalCobleDVRActualGammaAWholeTauDenseAccess

/-! Genuine local Euler projections on the actual Γ cover, all
compatible on actual W overlaps and each Cartesian over the original
K coefficient. One nonempty actual Γ_A reference handles every pair
of complementary axis neighborhoods. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev C := originalCobleDVRSecondEulerGammaOpenCover K (v K)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev H : (OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)).OpenCover :=
  (C K).pullback₂ (q K)
private abbrev ref : (C K).I₀ := Sum.inl ()

def originalCobleDVRActualEulerCoverLocalMap
    (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
    (i : (C K).I₀) : pullback ((C K).f i) (q K) ⟶ standardBinaryProj K :=
  match i with
  | Sum.inl _ => originalCobleDVRActualGammaAFiniteEulerProjection K A Q
  | Sum.inr T => originalCobleDVRSecondPhysicalAxisChosenProjection K (v K) T.1 T.2

variable (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
variable (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q)
private abbrev z := originalCobleDVRActualEulerCoverLocalMap K A Q

include P in
theorem originalCobleDVRActualEulerCoverLocalMap_reference (i : (C K).I₀) :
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
    exact originalCobleDVRSecondEuler_actual_mixed_overlap_agreement K A Q P T.1 T.2

include P in
theorem originalCobleDVRActualEulerCoverLocalMap_pairwise (i j : (C K).I₀) :
    pullback.fst ((H K).f i) ((H K).f j)≫z K A Q i =
      pullback.snd ((H K).f i) ((H K).f j)≫z K A Q j := by
  let R : Scheme.{u} := (H K).X (ref K)
  let a₀ := (H K).f (ref K)
  let a₁ := (H K).f i
  let a₂ := (H K).f j
  let _ : IsOpenImmersion a₀ := Scheme.Cover.map_prop (P := @IsOpenImmersion) (H K) (ref K)
  let _ : IsOpenImmersion a₁ := Scheme.Cover.map_prop (P := @IsOpenImmersion) (H K) i
  let _ : IsOpenImmersion a₂ := Scheme.Cover.map_prop (P := @IsOpenImmersion) (H K) j
  have hN := originalCobleDVRActualGammaAWholeTauDenseAccess_nonempty K A Q
  let _ : Nonempty R := ⟨originalCobleDVRActualGammaAWholeTauDenseAccess K A Q (Classical.choice hN)⟩
  exact originalCobleDVRSecondW_reference_open_compatibility K (v K) a₀ a₁ a₂
    (z K A Q (ref K)) (z K A Q i) (z K A Q j)
    (originalCobleDVRActualEulerCoverLocalMap_reference K A Q P i)
    (originalCobleDVRActualEulerCoverLocalMap_reference K A Q P j)

theorem originalCobleDVRActualEulerCoverLocalMap_cartesian (i : (C K).I₀) :
    IsPullback (pullback.fst ((C K).f i) (q K)) (z K A Q i)
      ((C K).f i≫originalCobleDVRSecondEulerGammaToK K (v K)) (standardBinaryProjection K) := by
  cases i with
  | inl u =>
    exact (originalCobleDVRActualGammaAFiniteEulerProjection_cartesian K A Q).flip
  | inr T =>
    have h := originalCobleDVRSecondPhysicalAxisChosenProjection_cartesian K (v K) T.1 T.2
    have he : originalCobleDVRSecondCentreActualToK K (v K) T.2.r.U =
        originalCobleDVRSecondCenterAffineChart K (v K) T.2.r.U≫originalCobleDVRSecondEulerGammaToK K (v K) :=
      originalCobleDVRSecondCentreActualToK_from_original_first K (v K) T.2.r.U
    exact (congrArg (fun r => IsPullback (pullback.fst ((C K).f (Sum.inr T)) (q K))
      (z K A Q (Sum.inr T)) r (standardBinaryProjection K)) he).mp h.flip

end EPIPaperISexticProj.E0AlgebraicSpecialization
