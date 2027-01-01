import EPIPaperISexticOriginalCobleDVRSecondAxisNativeReadRestriction
import EPIPaperISexticOriginalCobleDVRSecondAxisNativePoleRead
import EPIPaperISexticOriginalCobleDVRSecondNativeRestrictedIndex

/-! The genuine original binary chart coefficient read is independent
of the chosen binary subopen. Consequently its polynomial, pole, and
homogeneous degree-six/twenty inputs transport to every smaller actual
first affine through the exact same Γ quotient restriction. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev S := Proj (grade K)
private abbrev X (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev f (U : (Y K v).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K v U

theorem originalCobleDVRSecondAxisNativeChartRead_full_axis
    (U : (Y K v).affineOpens) (V : (S K).Opens) (hV : ⊤≤(f K v U)⁻¹ᵁ V)
    (i : Fin 2) (hi : V≤X K i) (z : standardBinaryChartRing K i) :
    originalCobleDVRSecondAxisNativeChartRead K v U V hV i hi z =
      originalCobleDVRSecondAxisNativeRead K v U (X K i)
        (hV.trans ((f K v U).preimage_mono hi))
        (Proj.awayToSection (grade K) (MvPolynomial.X i : Poly K) z) := by
  let l := Proj.awayToSection (grade K) (MvPolynomial.X i : Poly K)
  let r := (S K).presheaf.map (homOfLE hi).op
  let a := (f K v U).appLE V ⊤ hV
  let g := (Scheme.ΓSpecIso (CommRingCat.of (D K v U))).hom
  let b := (f K v U).appLE (X K i) ⊤ (hV.trans ((f K v U).preimage_mono hi))
  have h : r≫a=b := (f K v U).map_appLE hV (homOfLE hi).op
  change g (a (r (l z)))=g (b (l z))
  exact congrArg g (ConcreteCategory.congr_hom h (l z))

theorem originalCobleDVRSecondAxisNativeChartRead_actual_restriction
    {U W : (Y K v).affineOpens} (h : W≤U)
    (V₀ V₁ : (S K).Opens) (h₀ : ⊤≤(f K v U)⁻¹ᵁ V₀) (h₁ : ⊤≤(f K v W)⁻¹ᵁ V₁)
    (i : Fin 2) (hX₀ : V₀≤X K i) (hX₁ : V₁≤X K i) (z : standardBinaryChartRing K i) :
    originalCobleDVRSecondNativeCentreRestriction K v h
      (originalCobleDVRSecondAxisNativeChartRead K v U V₀ h₀ i hX₀ z) =
      originalCobleDVRSecondAxisNativeChartRead K v W V₁ h₁ i hX₁ z := by
  let r := originalCobleDVRSecondCentreAffineRestriction K v h
  have e : originalCobleDVRSecondNativeCentreRestriction K v h=r := rfl
  rw [e,originalCobleDVRSecondAxisNativeChartRead_full_axis,
    originalCobleDVRSecondAxisNativeChartRead_full_axis]
  exact originalCobleDVRSecondAxisNativeRead_smaller_actual_affine K v h (X K i)
    (h₀.trans ((f K v U).preimage_mono hX₀)) (h₁.trans ((f K v W).preimage_mono hX₁))
    (Proj.awayToSection (grade K) (MvPolynomial.X i : Poly K) z)

theorem originalCobleDVRSecondAxisNativePolyRead_actual_restriction
    {U W : (Y K v).affineOpens} (h : W≤U)
    (V₀ V₁ : (S K).Opens) (h₀ : ⊤≤(f K v U)⁻¹ᵁ V₀) (h₁ : ⊤≤(f K v W)⁻¹ᵁ V₁)
    (i : Fin 2) (hX₀ : V₀≤X K i) (hX₁ : V₁≤X K i) (z : K[X]) :
    originalCobleDVRSecondNativeCentreRestriction K v h
      (originalCobleDVRSecondAxisNativePolyRead K v U V₀ h₀ i hX₀ z) =
      originalCobleDVRSecondAxisNativePolyRead K v W V₁ h₁ i hX₁ z :=
  originalCobleDVRSecondAxisNativeChartRead_actual_restriction K v h V₀ V₁ h₀ h₁ i hX₀ hX₁
    (standardBinaryHomogenizeChart K i z)

end EPIPaperISexticProj.E0AlgebraicSpecialization
