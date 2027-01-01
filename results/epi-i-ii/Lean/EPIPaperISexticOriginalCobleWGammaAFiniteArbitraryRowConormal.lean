import EPIPaperISexticOriginalCobleWActualEulerNativeRowChoice
import EPIPaperICobleNativeLinearRowConormalScale
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteNativeProjectedRatio


/-! Arbitrary native lifted row equals the literal original finite chosen reference row in I/I², including every true smaller first affine. -/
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

def originalCobleWGammaAFiniteReferenceRow (A : D K) (r : Q K A) (i : Fin 2) :
    actualReesIndex (I K (U K A)) :=
  if i=0 then r.s else originalCobleDVRActualGammaAFiniteCorrectedNativeRow K A r

theorem original_Coble_W_actual_GammaA_finite_arbitrary_row_conormal
    (A : D K) (r : Q K A) (i : Fin 2) (S : OriginalCobleWActualGammaARow K A r i) :
    S.index.val-(originalCobleWGammaAFiniteReferenceRow K A r i).val∈(I K (U K A))^2 := by
  let q := Ideal.Quotient.mk (I K (U K A))
  let x := originalCobleDVRActualGammaAFrameUnitSection K A A.y
  let a : Γ(Y K,(U K A).val) := if i=0 then 1 else x^2
  let b : Γ(Y K,(U K A).val) := if i=0 then 0 else 1
  have hd : q (x^2) = originalCobleDVRActualGammaAFiniteEulerDelta K A := rfl
  have hA : q S.left=q a := S.left_read.trans (by
    by_cases h : i=0
    · simp [a,h]
    · simp only [a,h,ite_false]
      exact hd.symm)
  have hB : q S.right=q b := S.right_read.trans (by
    by_cases h : i=0 <;> simp [b,h])
  have h := actual_native_linear_row_conormal_same_lifts (I K (U K A)) r.s.val r.t.val
    a b S.left S.right r.s.property.1 r.t.property.1 hA hB
  have hRef : (originalCobleWGammaAFiniteReferenceRow K A r i).val=a*r.s.val+b*r.t.val := by
    by_cases h : i=0
    · simp [originalCobleWGammaAFiniteReferenceRow,a,b,h]
    · simp only [originalCobleWGammaAFiniteReferenceRow,a,b,h,ite_false,one_mul]
      change r.t.val+x^2*r.s.val=x^2*r.s.val+r.t.val
      exact add_comm _ _
  rw [S.index_eq,hRef]
  exact h

theorem original_Coble_W_actual_GammaA_finite_arbitrary_row_conormal_restrict
    (A : D K) (r : Q K A) (i : Fin 2) (S : OriginalCobleWActualGammaARow K A r i)
    (V : (Y K).affineOpens) (h : V≤U K A) :
    ρ K h S.index.val-ρ K h (originalCobleWGammaAFiniteReferenceRow K A r i).val∈(I K V)^2 := by
  let J := I K (U K A)
  let θ := ρ K h
  have hMap : (J^2).map θ=(I K V)^2 := by
    rw [Ideal.map_pow,originalCobleDVRSecondCentre_restriction_eq K (v K) h]
  have hMem : θ (S.index.val-(originalCobleWGammaAFiniteReferenceRow K A r i).val)∈(I K V)^2 :=
    (congrArg (fun J' => θ (S.index.val-(originalCobleWGammaAFiniteReferenceRow K A r i).val)∈J') hMap).mp
      (Ideal.mem_map_of_mem θ (original_Coble_W_actual_GammaA_finite_arbitrary_row_conormal K A r i S))
  exact (congrArg (fun z => z∈(I K V)^2) (map_sub θ _ _)).mp hMem
end EPIPaperISexticProj.E0AlgebraicSpecialization
