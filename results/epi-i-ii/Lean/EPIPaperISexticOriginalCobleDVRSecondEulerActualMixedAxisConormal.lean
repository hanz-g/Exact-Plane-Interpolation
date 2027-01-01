import EPIPaperISexticOriginalCobleDVRActualGammaACommonBothCoframes
import EPIPaperISexticOriginalCobleDVRSecondPhysicalAxisRestrictedCoefficients
import EPIPaperISexticOriginalCobleDVRSecondEulerActualCommonAffine

/-! On the genuine common physical V, the *chosen* axis normalizing
unit and pole correction agree modulo I² with the matching Euler
coframe from the very same Γ_A frame. No new reciprocal frame or
arbitrary comparison ring is substituted. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev B (V : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) V
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (I K V)
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev g (A : D K) := A.α*A.g+A.b*τ K
private abbrev L (A : D K) (V : (Y K).affineOpens) (h : V≤U K A) :=
  originalCobleDVRActualGammaAFrameCommonSection K A V h
private abbrev j (b : Bool) : Fin 3 := if b then 1 else 2
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev d (j : Fin 3) := Proj.basicOpen (originalCobleDVRPlaneGrading K)
  (MvPolynomial.X j : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev W (b : Bool) := originalCobleDVRSecondEulerActualCommonBinaryOpen K b
private abbrev T₀ (b : Bool) := originalCobleDVRSecondEulerActualCommonPlaneOpen K b
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V

variable (A : D K) (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b)
variable (V : (Y K).affineOpens) (h₀ : V≤U K A) (h₁ : V≤T.r.U)
variable (hW : ⊤≤(f K V)⁻¹ᵁ W K b) (hT : V.val≤(π K)⁻¹ᵁ T₀ K b)
private abbrev a' := originalCobleDVRSecondPhysicalAxisRestrictedScale K (v K) b T V h₁
private abbrev d' := originalCobleDVRSecondPhysicalAxisRestrictedDen K (v K) b T V h₁
private abbrev c' := (originalCobleDVRSecondAxisNativePolyRead K (v K) V (W K b) hW (k b) (commonBinaryOpen_le_axis K b))
  (originalCobleDVRSecondAxisEulerNumerator K b)*(↑((d' K b T V h₁)⁻¹) : B K V)
private abbrev F := originalCobleDVRSecondAffineRestriction K (v K) h₁ T.r.tg.val

theorem originalCobleDVRSecondEuler_actual_mixed_axis_F_read :
    F K b T V h₁ = originalCobleDVRFirstFixedSexticOnAffine K (v K) (j b) V (T₀ K b) inf_le_right hT := by
  let R := originalCobleDVRSecondAffineRestriction K (v K) h₁
  have h₁' := originalCobleDVRFirstAffine_fixed_sextic_actual_restriction K (v K)
    h₁ (j b) (d K (j b)) le_rfl T.hU
  have h₂ := originalCobleDVRFirstAffine_fixed_sextic_independent_of_relative_subopen K (v K)
    (j b) V (T₀ K b) inf_le_right hT
  exact (congrArg R T.hg).trans (h₁'.trans h₂.symm)

include hT in
theorem originalCobleDVRSecondEuler_actual_mixed_axis_conormal
    (α c : Γ(Y K,V.val)) (hα : q K V α=(a' K b T V h₁ : B K V))
    (hc : q K V c=c' K b T V h₁ hW) :
    (if b then L K A V h₀ (A.y^4*g K A+A.y^2*τ K) else L K A V h₀ (g K A)) -
      (α*F K b T V h₁-c*originalCobleDVRSecondAffineTau K (v K) V)∈(I K V)^2 := by
  have hF := originalCobleDVRSecondEuler_actual_mixed_axis_F_read K b T V h₁ hT
  have ha := originalCobleDVRSecondPhysicalAxis_restricted_normalizing_scale K (v K) b T V h₁
    (W K b) hW (commonBinaryOpen_le_axis K b)
  have hd := originalCobleDVRSecondPhysicalAxis_restricted_denominator K (v K) b T V h₁
    (W K b) hW (commonBinaryOpen_le_axis K b)
  let hX := originalCobleDVRSecondEulerActualCommonBinaryOpen_le_X K b
  let hZ := originalCobleDVRSecondEulerActualCommonBinaryOpen_le_Z K b
  let hWi := originalCobleDVRSecondEulerActualCommonBinaryOpen_le_form K b
  let hP := originalCobleDVRSecondEulerActualCommonBinaryOpen_le_P K b
  cases b
  · have H := originalCobleDVRActualGammaA_common_finite_axis_coframe K A V h₀ (j false)
      (T₀ K false) inf_le_left inf_le_right hT (W K false) hW hZ hWi hP (a' K false T V h₁) (d' K false T V h₁) ha hd α c hα hc
    change L K A V h₀ (g K A)-(α*F K false T V h₁-c*originalCobleDVRSecondAffineTau K (v K) V)∈(I K V)^2
    exact (congrArg (fun z => L K A V h₀ (g K A)-(α*z-c*originalCobleDVRSecondAffineTau K (v K) V)∈(I K V)^2) hF).mpr H
  · obtain ⟨a₀,ha₀,d₀,hd₀⟩ := originalCobleDVRSecondAxisNativeScale_exists K (v K)
      V (W K true) hW 1 (j true) hZ hWi hP
    obtain ⟨α₀,hα₀⟩ := Ideal.Quotient.mk_surjective (a₀ : B K V)
    let c₀ := (originalCobleDVRSecondAxisNativePolyRead K (v K) V (W K true) hW 1 hZ)
      (originalCobleDVRSecondAxisEulerNumerator K false)*(↑(d₀⁻¹) : B K V)
    obtain ⟨c₀',hc₀⟩ := Ideal.Quotient.mk_surjective c₀
    have H := (originalCobleDVRActualGammaA_common_both_axis_coframes K A V h₀ (j true)
      (T₀ K true) inf_le_left inf_le_right hT (W K true) hW hX hZ hWi hP
      a₀ (a' K true T V h₁) d₀ (d' K true T V h₁) ha₀ ha hd₀ hd α₀ α c₀' c hα₀ hα hc₀ hc).2
    change L K A V h₀ (A.y^4*g K A+A.y^2*τ K)-(α*F K true T V h₁-c*originalCobleDVRSecondAffineTau K (v K) V)∈(I K V)^2
    exact (congrArg (fun z => L K A V h₀ (A.y^4*g K A+A.y^2*τ K)-
      (α*z-c*originalCobleDVRSecondAffineTau K (v K) V)∈(I K V)^2) hF).mpr H

end EPIPaperISexticProj.E0AlgebraicSpecialization
