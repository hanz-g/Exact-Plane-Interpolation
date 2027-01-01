import EPIPaperISexticOriginalCobleDVRSecondAxisNativeChartRestriction

/-! The actual homogeneous degree-six/twenty reads and each original
marked Euler pole transport to smaller physical first affines, using
their literal homogeneous fractions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory HomogeneousLocalization
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev S := Proj (grade K)
private abbrev X (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev f (U : (Y K v).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K v U
private abbrev g (U : (Y K v).affineOpens) (V : (S K).Opens) (hV : ⊤≤(f K v U)⁻¹ᵁ V) :=
  originalCobleDVRSecondAxisNativeRead K v U V hV

theorem originalCobleDVRSecondAxisNativeHomogeneousCoeff_actual_restriction
    {U W : (Y K v).affineOpens} (h : W≤U)
    (V₀ V₁ : (S K).Opens) (h₀ : ⊤≤(f K v U)⁻¹ᵁ V₀) (h₁ : ⊤≤(f K v W)⁻¹ᵁ V₁)
    (i : Fin 2) (hX₀ : V₀≤X K i) (hX₁ : V₁≤X K i)
    (d : ℕ) (F : Poly K) (hF : F∈grade K d) :
    originalCobleDVRSecondNativeCentreRestriction K v h
      (g K v U V₀ h₀ (originalCobleGammaBinaryHomogeneousCoeff K i d F hF V₀ hX₀)) =
      g K v W V₁ h₁ (originalCobleGammaBinaryHomogeneousCoeff K i d F hF V₁ hX₁) := by
  let z : standardBinaryChartRing K i :=
    Away.mk (grade K) (standardBinaryVar_mem K i) d F
      (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hF)
  change originalCobleDVRSecondNativeCentreRestriction K v h
    (originalCobleDVRSecondAxisNativeChartRead K v U V₀ h₀ i hX₀ z) =
      originalCobleDVRSecondAxisNativeChartRead K v W V₁ h₁ i hX₁ z
  exact originalCobleDVRSecondAxisNativeChartRead_actual_restriction K v h V₀ V₁ h₀ h₁ i hX₀ hX₁ z

theorem originalCobleDVRSecondAxisNativePole_actual_restriction
    {U W : (Y K v).affineOpens} (h : W≤U)
    (V₀ V₁ : (S K).Opens) (h₀ : ⊤≤(f K v U)⁻¹ᵁ V₀) (h₁ : ⊤≤(f K v W)⁻¹ᵁ V₁)
    (i : Fin 2) (hX₀ : V₀≤X K i) (hX₁ : V₁≤X K i) (j : Fin 3) :
    originalCobleDVRSecondNativeCentreRestriction K v h
      (g K v U V₀ h₀ (originalCobleGammaEulerPoleValue K i j V₀ hX₀)) =
      g K v W V₁ h₁ (originalCobleGammaEulerPoleValue K i j V₁ hX₁) :=
  originalCobleDVRSecondAxisNativeHomogeneousCoeff_actual_restriction K v h V₀ V₁ h₀ h₁ i hX₀ hX₁
    1 (originalCobleGammaEulerPoleForm K j) (originalCobleGammaEulerPoleForm_homogeneous K j)

end EPIPaperISexticProj.E0AlgebraicSpecialization
