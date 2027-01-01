import EPIPaperISexticOriginalCobleWActualEulerNativeRowChoice
import EPIPaperICobleNativeLinearRowConormalScale
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalNativeCorrectedRow

/-! Arbitrary native lifted row equals the literal original reciprocal chosen reference row in I/I², including every true smaller first affine. -/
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
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev ρ {U V : (Y K).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K (v K) h).hom

def originalCobleWGammaAReciprocalReferenceRow (A : D K) (r : Q K A) (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r) (i : Fin 2) :
    actualReesIndex (I K (U K A)) :=
  if i=0 then originalCobleDVRActualGammaAReciprocalCorrectedNativeRow K A r P else P.s

theorem original_Coble_W_actual_GammaA_reciprocal_arbitrary_row_conormal
    (A : D K) (r : Q K A) (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r) (i : Fin 2) (S : OriginalCobleWActualGammaAReciprocalRow K A r P i) :
    S.index.val-(originalCobleWGammaAReciprocalReferenceRow K A r P i).val∈(I K (U K A))^2 := by
  let q := Ideal.Quotient.mk (I K (U K A))
  let x := originalCobleDVRActualGammaAReciprocalCoordinateLift K A
  let a : Γ(Y K,(U K A).val) := if i=0 then x^2 else 1
  let b : Γ(Y K,(U K A).val) := if i=0 then -1 else 0
  have hd : q (x^2) = originalCobleDVRActualGammaAReciprocalEulerDelta K A :=
    (map_pow q x 2).trans (congrArg (·^2) (originalCobleDVRActualGammaA_reciprocal_lift_eq K A))
  have hA : q S.left=q a := S.left_read.trans (by
    by_cases h : i=0
    · simp only [a,h,ite_true]
      exact hd.symm
    · simp [a,h])
  have hB : q S.right=q b := S.right_read.trans (by
    by_cases h : i=0 <;> simp [b,h])
  have h := actual_native_linear_row_conormal_same_lifts (I K (U K A)) P.s.val r.t.val
    a b S.left S.right P.s.property.1 r.t.property.1 hA hB
  have hRef : (originalCobleWGammaAReciprocalReferenceRow K A r P i).val=a*P.s.val+b*r.t.val := by
    by_cases h : i=0
    · simp [originalCobleWGammaAReciprocalReferenceRow,a,b,h,originalCobleDVRActualGammaAReciprocalCorrectedNativeRow,reciprocalEulerNativeRow,x,sub_eq_add_neg]
    · simp [originalCobleWGammaAReciprocalReferenceRow,a,b,h]
  rw [S.index_eq,hRef]
  exact h

theorem original_Coble_W_actual_GammaA_reciprocal_arbitrary_row_conormal_restrict
    (A : D K) (r : Q K A) (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r) (i : Fin 2) (S : OriginalCobleWActualGammaAReciprocalRow K A r P i)
    (V : (Y K).affineOpens) (h : V≤U K A) :
    ρ K h S.index.val-ρ K h (originalCobleWGammaAReciprocalReferenceRow K A r P i).val∈(I K V)^2 := by
  let J := I K (U K A)
  let θ := ρ K h
  have hMap : (J^2).map θ=(I K V)^2 := by
    rw [Ideal.map_pow,originalCobleDVRSecondCentre_restriction_eq K (v K) h]
  have hMem : θ (S.index.val-(originalCobleWGammaAReciprocalReferenceRow K A r P i).val)∈(I K V)^2 :=
    (congrArg (fun J' => θ (S.index.val-(originalCobleWGammaAReciprocalReferenceRow K A r P i).val)∈J') hMap).mp
      (Ideal.mem_map_of_mem θ (original_Coble_W_actual_GammaA_reciprocal_arbitrary_row_conormal K A r P i S))
  exact (congrArg (fun z => z∈(I K V)^2) (map_sub θ _ _)).mp hMem
end EPIPaperISexticProj.E0AlgebraicSpecialization
