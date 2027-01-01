import EPIPaperISexticOriginalCobleDVRActualGammaASameFrameCommonRows

/-! In the true common affine of the same original moving Γ_A frame D,
the four actual Euler row indices have the conormal horizontal scales
needed by the target, for the literal chosen lift of the reciprocal
binary coordinate. Its lift is immaterial modulo this same I². -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (J K V)
private abbrev L (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :=
  (originalCobleDVRSecondAffineRestriction K (v K) hV).hom.comp (originalCobleDVRActualGammaAFrameUnitSection K A)
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
private abbrev τ := originalCobleDVRReesAwayCoeff K (v K) (d K) (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev g (A : D K) := A.α*A.g+A.b*τ K
private abbrev S := Proj (grade K)
private abbrev X (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V


private theorem ideal_square_coefficient_lift_difference
    {R : Type u} [CommRing R] (I : Ideal R) (a b g : R)
    (hab : Ideal.Quotient.mk I a=Ideal.Quotient.mk I b) (hg : g∈I) :
    (a^2-b^2)*g ∈ I^2 := by
  have hd : a^2-b^2∈I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,map_pow,map_pow,hab,sub_self])
  rw [pow_two I]
  exact Ideal.mul_mem_mul hd hg

theorem original_Coble_DVR_GammaA_target_native_horizontal_rows
    (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A)
    (W : (S K).Opens) (hW : ⊤≤(f K V)⁻¹ᵁ W) (hX : W≤X K 0) (hZ : W≤X K 1)
    (x' : Γ(Y K,V.val))
    (hx' : q K V x'=originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW 0 hX Polynomial.X)
    (t₀ t₁ s₀ s₁ : actualReesIndex (J K V))
    (ht₀ : t₀.val=L K A V hV (g K A))
    (ht₁ : t₁.val=L K A V hV (τ K)+(L K A V hV A.y)^2*L K A V hV (g K A))
    (hs₀ : s₀.val=x'^2*L K A V hV (A.y^4*g K A+A.y^2*τ K)-L K A V hV (τ K))
    (hs₁ : s₁.val=L K A V hV (A.y^4*g K A+A.y^2*τ K)) :
    s₀.val-(L K A V hV A.y)^2*t₀.val∈(J K V)^2 ∧
    s₁.val-(L K A V hV A.y)^2*t₁.val∈(J K V)^2 := by
  let y := L K A V hV A.y
  let G := L K A V hV (g K A)
  let Ginf := L K A V hV (A.y^4*g K A+A.y^2*τ K)
  let T := L K A V hV (τ K)
  obtain ⟨x,hx,_,hL,hM,_⟩ :=
    originalCobleDVRActualGammaA_same_frame_common_euler_rows K A V hV W hW hX hZ
  have hg : Ginf∈J K V :=
    (congrArg (fun z => z∈J K V) hs₁).mp s₁.property.1
  have hd := ideal_square_coefficient_lift_difference (J K V) x' x Ginf (hx'.trans hx.symm) hg
  have hEq : (x'^2*Ginf-T)-y^2*G = ((x^2*Ginf-T)-y^2*G)+(x'^2-x^2)*Ginf := by ring
  constructor
  · rw [hs₀, ht₀]
    exact (congrArg (fun z => z∈(J K V)^2) hEq).mpr (((J K V)^2).add_mem hL hd)
  · rw [hs₁,ht₁]
    exact hM

end EPIPaperISexticProj.E0AlgebraicSpecialization
