import EPIPaperISexticOriginalCobleDVRActualEulerCoverLocalMaps

/-! The literal global second exceptional W of the original specified
marked DVR arc carries its actual global Euler ruling. The proof glues
the true original Γ_A and complementary physical axis projections,
with the previously established genuine actual local Cartesian
squares. No product model is assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev C := originalCobleDVRSecondEulerGammaOpenCover K (v K)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev r := originalCobleDVRSecondEulerGammaToK K (v K)

def originalCobleDVRActualEulerProjection_from_frame
    (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
    (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q) :
    W K ⟶ standardBinaryProj K :=
  originalCobleDVRSecondW_glueActualEulerProjection K (v K) (C K)
    (originalCobleDVRActualEulerCoverLocalMap K A Q)
    (originalCobleDVRActualEulerCoverLocalMap_pairwise K A Q P)

theorem originalCobleDVRActualEulerProjection_from_frame_local
    (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
    (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q)
    (i : (C K).I₀) :
    pullback.snd ((C K).f i) (q K)≫originalCobleDVRActualEulerProjection_from_frame K A Q P =
      originalCobleDVRActualEulerCoverLocalMap K A Q i :=
  originalCobleDVRSecondW_glueActualEulerProjection_local K (v K) (C K)
    (originalCobleDVRActualEulerCoverLocalMap K A Q)
    (originalCobleDVRActualEulerCoverLocalMap_pairwise K A Q P) i

theorem originalCobleDVRActualEulerProjection_from_frame_cartesian
    (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
    (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q) :
    IsPullback (q K) (originalCobleDVRActualEulerProjection_from_frame K A Q P)
      (r K) (standardBinaryProjection K) :=
  originalCobleDVRSecondW_glueActualEulerProjection_cartesian K (v K) (C K)
    (originalCobleDVRActualEulerCoverLocalMap K A Q)
    (originalCobleDVRActualEulerCoverLocalMap_pairwise K A Q P)
    (originalCobleDVRActualEulerCoverLocalMap_cartesian K A Q)

abbrev originalCobleDVRActualEulerChosenFrame := originalCobleDVRActualGammaAEulerFrameData K
def originalCobleDVRActualEulerChosenFiniteOrdered :=
  Classical.choice (originalCobleDVRActualGammaAFiniteEulerOrderedData_nonempty K (originalCobleDVRActualEulerChosenFrame K))
def originalCobleDVRActualEulerChosenReciprocalOrdered :=
  Classical.choice (originalCobleDVRActualGammaAReciprocalEulerOrderedData_nonempty K (originalCobleDVRActualEulerChosenFrame K)
    (originalCobleDVRActualEulerChosenFiniteOrdered K))

/-- The actual global Euler ruling p_z of the original second W. -/
def originalCobleDVRSecondActualEulerProjection : W K ⟶ standardBinaryProj K :=
  originalCobleDVRActualEulerProjection_from_frame K (originalCobleDVRActualEulerChosenFrame K)
    (originalCobleDVRActualEulerChosenFiniteOrdered K) (originalCobleDVRActualEulerChosenReciprocalOrdered K)

theorem originalCobleDVRSecondActualEulerProjection_cartesian :
    IsPullback (q K) (originalCobleDVRSecondActualEulerProjection K) (r K) (standardBinaryProjection K) :=
  originalCobleDVRActualEulerProjection_from_frame_cartesian K _ _ _

theorem originalCobleDVRSecondActualEulerProjection_GammaA :
    pullback.snd (originalCobleGammaConormalAChart K) (q K)≫originalCobleDVRSecondActualEulerProjection K =
      originalCobleDVRActualGammaAFiniteEulerProjection K (originalCobleDVRActualEulerChosenFrame K)
        (originalCobleDVRActualEulerChosenFiniteOrdered K) :=
  originalCobleDVRActualEulerProjection_from_frame_local K _ _ _ (Sum.inl ())

theorem originalCobleDVRSecondActualEulerProjection_axis (b : Bool)
    (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b) :
    pullback.snd (originalCobleDVRSecondCenterAffineChart K (v K) T.r.U) (q K)≫
      originalCobleDVRSecondActualEulerProjection K =
      originalCobleDVRSecondPhysicalAxisChosenProjection K (v K) b T :=
  originalCobleDVRActualEulerProjection_from_frame_local K _ _ _ (Sum.inr ⟨b,T⟩)

/-- Exact product over original Γ and original field, with actual
projection legs. -/
def originalCobleDVRSecondActualEulerProductIso :
    W K ≅ pullback (r K) (standardBinaryProjection K) :=
  (originalCobleDVRSecondActualEulerProjection_cartesian K).isoPullback

theorem originalCobleDVRSecondActualEulerProductIso_fst :
    (originalCobleDVRSecondActualEulerProductIso K).hom≫pullback.fst (r K) (standardBinaryProjection K)=q K :=
  (originalCobleDVRSecondActualEulerProjection_cartesian K).isoPullback_hom_fst

theorem originalCobleDVRSecondActualEulerProductIso_snd :
    (originalCobleDVRSecondActualEulerProductIso K).hom≫pullback.snd (r K) (standardBinaryProjection K)=
      originalCobleDVRSecondActualEulerProjection K :=
  (originalCobleDVRSecondActualEulerProjection_cartesian K).isoPullback_hom_snd

end EPIPaperISexticProj.E0AlgebraicSpecialization
