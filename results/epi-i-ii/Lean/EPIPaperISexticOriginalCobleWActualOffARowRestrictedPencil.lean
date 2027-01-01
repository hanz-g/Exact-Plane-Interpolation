import EPIPaperISexticOriginalCobleWActualEulerNativeRowChoice
import EPIPaperICobleNativeEulerRowRestrictionConormal

/-! The actual chosen off-A native row is read in the same smaller
original affine coefficient ring, with the literal restricted
normalization coefficients. No actual parameter or row is changed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D (U : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) U
private abbrev I (U : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal U
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b
private abbrev c (b : Bool) (Z : T K b) := (originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b Z)
  (originalCobleDVRSecondAxisEulerNumerator K b)*(↑(Z.d⁻¹) : D K Z.r.U)
private abbrev δ (b : Bool) (Z : T K b) :=
  ((originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b Z) Polynomial.X)^2
private abbrev ρ {U V : (Y K).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K (v K) h).hom
private abbrev φ {U V : (Y K).affineOpens} (h : V≤U) := originalCobleDVRSecondNativeCentreRestriction K (v K) h

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_offA_row_restricted_normalized_pencil
    (b : Bool) (Z : T K b) (i : Fin 2) (R : OriginalCobleWActualOffARow K b Z i)
    (V : (Y K).affineOpens) (h : V≤Z.r.U) (a' c' δ' : Γ(Y K,V.val))
    (ha : Ideal.Quotient.mk (I K V) a'=φ K h (Z.a : D K Z.r.U))
    (hc : Ideal.Quotient.mk (I K V) c'=φ K h (c K b Z))
    (hδ : Ideal.Quotient.mk (I K V) δ'=φ K h (δ K b Z)) :
    ρ K h R.index.val-nativeEulerNormalizedPencilRow b i (ρ K h Z.r.tτ.val)
      (ρ K h Z.r.tg.val) a' c' δ'∈(I K V)^2 := by
  let ρ' := ρ K h
  have hMap := originalCobleDVRSecondCentre_restriction_eq K (v K) h
  have ht : ρ' Z.r.tτ.val∈I K V :=
    (congrArg (fun L : Ideal Γ(Y K,V.val) => ρ' Z.r.tτ.val∈L) hMap).mp
      (Ideal.mem_map_of_mem ρ' Z.r.tτ.property.1)
  have hs : ρ' Z.r.tg.val∈I K V :=
    (congrArg (fun L : Ideal Γ(Y K,V.val) => ρ' Z.r.tg.val∈L) hMap).mp
      (Ideal.mem_map_of_mem ρ' Z.r.tg.property.1)
  have H := actual_native_Euler_row_lift_conormal_under_restriction (I K Z.r.U) (I K V)
    ρ' (φ K h) (originalCobleDVRSecondNativeCentreRestriction_mk K (v K) h)
    b i Z.r.tτ.val Z.r.tg.val R.left R.right (Z.a : D K Z.r.U) (c K b Z) (δ K b Z)
    a' c' δ' ht hs R.left_read R.right_read ha hc hδ
  rw [R.index_eq]
  exact H
end EPIPaperISexticProj.E0AlgebraicSpecialization
