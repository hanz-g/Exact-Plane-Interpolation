import EPIPaperISexticOriginalCobleWGammaAReciprocalArbitraryRowConormal
import EPIPaperISexticOriginalCobleWActualMixedAxisRowPencil

/-! The actual reciprocal chosen reference row is literally the same common
Gamma_A native normalized pencil. Arbitrary chosen lifts have its
same conormal class after restricting to any physical first-affine. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev ρ {U V : (Y K).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K (v K) h).hom
private abbrev L (A : D K) (V : (Y K).affineOpens) (h : V≤U K A) :=
  originalCobleDVRActualGammaAFrameCommonSection K A V h
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev g (A : D K) := A.α*A.g+A.b*τ K

theorem original_Coble_W_actual_GammaA_reciprocal_reference_is_common_pencil
    (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A) (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q) (i : Fin 2) (V : (Y K).affineOpens) (h : V≤U K A) :
    ρ K h (originalCobleWGammaAReciprocalReferenceRow K A Q P i).val=originalCobleWActualGammaACommonPencil K A true i V h := by
  let y := originalCobleDVRActualGammaAReciprocalCoordinateLift K A
  let δ := (ρ K h y)^2
  let t := originalCobleDVRSecondAffineTau K (v K) V
  let G := L K A V h (A.y^4*g K A+A.y^2*τ K)
  have ht : ρ K h Q.t.val=t :=
    (congrArg (ρ K h) Q.ht).trans (originalCobleDVRSecondAffineTau_actual_restriction K (v K) h)
  have hG : ρ K h P.s.val=G := congrArg (ρ K h) P.hs
  by_cases hi : i=0
  · have hRef : (originalCobleWGammaAReciprocalReferenceRow K A Q P i).val=y^2*P.s.val-Q.t.val := by
      simp [originalCobleWGammaAReciprocalReferenceRow,hi,originalCobleDVRActualGammaAReciprocalCorrectedNativeRow,reciprocalEulerNativeRow,y]
    have hMap : ρ K h (y^2*P.s.val-Q.t.val)=δ*G-t :=
      (map_sub (ρ K h) _ _).trans (congrArg₂ (·-·)
        ((map_mul (ρ K h) _ _).trans (congrArg₂ (·*·) (map_pow (ρ K h) y 2) hG)) ht)
    have hP : originalCobleWActualGammaACommonPencil K A true i V h=δ*G-t := by
      change nativeEulerNormalizedPencilRow true i t G 1 0 δ=_
      simp [nativeEulerNormalizedPencilRow,hi]
    exact (congrArg (ρ K h) hRef).trans (hMap.trans hP.symm)
  · have hRef : (originalCobleWGammaAReciprocalReferenceRow K A Q P i).val=P.s.val := by
      simp [originalCobleWGammaAReciprocalReferenceRow,hi]
    have hP : originalCobleWActualGammaACommonPencil K A true i V h=G := by
      change nativeEulerNormalizedPencilRow true i t G 1 0 δ=_
      simp [nativeEulerNormalizedPencilRow,hi]
    exact (congrArg (ρ K h) hRef).trans (hG.trans hP.symm)

theorem original_Coble_W_actual_GammaA_reciprocal_arbitrary_row_same_common_pencil
    (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A) (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q) (i : Fin 2) (R : OriginalCobleWActualGammaAReciprocalRow K A Q P i)
    (V : (Y K).affineOpens) (h : V≤U K A) :
    ρ K h R.index.val-originalCobleWActualGammaACommonPencil K A true i V h∈(I K V)^2 :=
  (congrArg (fun z => ρ K h R.index.val-z∈(I K V)^2)
    (original_Coble_W_actual_GammaA_reciprocal_reference_is_common_pencil K A Q P i V h)).mp
      (original_Coble_W_actual_GammaA_reciprocal_arbitrary_row_conormal_restrict K A Q P i R V h)

end EPIPaperISexticProj.E0AlgebraicSpecialization
