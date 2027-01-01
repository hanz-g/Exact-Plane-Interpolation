import EPIPaperISexticOriginalCobleGammaAOldIdealNativeEquation
import EPIProjPoweredDenominatorSection
import EPIProjNegativeHomogeneousPrincipalRange

/-! The actual O(-20) multiplication and the actual original
old ideal have the identical range on every nonempty affine
subopen of the native A chart of the binary normalization. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.IdealSheafData HomogeneousLocalization
open EPI.ProjNegativeHomogeneousMultiplication
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev X := Proj (grade K)
private abbrev W := originalCobleGammaBinaryNativeAffA K
private abbrev F := originalCobleGammaBranchPolynomialHomogeneous K
private abbrev Z := Proj.basicOpen (grade K) (coordZ K)

omit [CharZero K] [IsAlgClosed K] in
private theorem coordZpow20_grade : (coordZ K)^20 ∈ grade K 20 := by
  simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using SetLike.pow_mem_graded 20 (coordZ_grade K)

theorem original_Coble_Gamma_binary_A_native_P20_ne_zero :
    originalCobleGammaBinaryNativeAffA_P20 K ≠ 0 := by
  obtain ⟨_,hP,hn,_⟩ := originalCobleOldCenter_has_literal_twenty_factor_index K
  have hP' : actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K) ≠ 0 := hP ▸ hn
  have hg : originalCobleOldGammaTwentyFactorASection K ≠ 0 := by
    let φ := (Scheme.ΓSpecIso (CommRingCat.of (SrcA K))).inv.hom
    intro h
    exact hP' ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (SrcA K))).inv).1
      (h.trans (map_zero φ).symm))
  intro h
  apply hg
  let S := Spec (CommRingCat.of (SrcA K))
  let j : S ⟶ X K := literalSourceChartInclusion K 0
  let _ : IsOpenImmersion j := literalSourceChartInclusion_isOpenImmersion K 0
  let φ : Γ(X K,(W K).val) →+* Γ(S,⊤) := (j.appIso ⊤).hom.hom
  have h₀ : φ (originalCobleGammaBinaryNativeAffA_P20 K) =
      originalCobleOldGammaTwentyFactorASection K :=
    original_Coble_Gamma_binary_A_P20_maps_to_old_generator K
  exact h₀.symm.trans ((congrArg φ h).trans (map_zero φ))

theorem original_Coble_Gamma_J_native_range_on_affine_A
    (V : (X K).affineOpens) (hV : V.val ≤ (W K).val) (hNonempty : Nonempty V.val) :
    let m := negativeHomogeneousMultiplication (grade K) (F K)
      (originalCobleGammaBranchPolynomialHomogeneous_grade K)
    Function.Injective (m.app V.val) ∧
      Set.range (m.app V.val) = ((originalCobleGammaBinaryOldIdeal K).sections V.val : Set Γ(X K,V.val)) := by
  let I := originalCobleGammaBinaryOldIdeal K
  let _ : IsIntegral (X K) := literalSexticOriginalSource_isIntegral K
  let _ : Nonempty V.val := hNonempty
  let j : V.val ⟶ (W K).val := homOfLE hV
  let k : (W K).val ⟶ Z K := homOfLE (originalCobleGammaBinaryNativeAffA_le_Z K)
  let hZ := hV.trans (originalCobleGammaBinaryNativeAffA_le_Z K)
  let hD : V.val ≤ Proj.basicOpen (grade K) ((coordZ K)^20) :=
    hZ.trans (Proj.basicOpen_pow (grade K) (coordZ K) 20 (by decide)).ge
  let a := Proj.awayToSection (grade K) (coordZ K) (originalCobleGammaP20_Z_degreeZero K)
  let c := negativeHomogeneousActualChartCoeff (grade K) (coordZpow20_grade K) hD (F K)
    (originalCobleGammaBranchPolynomialHomogeneous_grade K)
  have hEq : c = (X K).presheaf.map j.op (originalCobleGammaBinaryNativeAffA_P20 K) := by
    have h₁ : (homOfLE hZ).op = k.op ≫ j.op := Subsingleton.elim _ _
    have h₂ : (X K).presheaf.map (homOfLE hZ).op =
        (X K).presheaf.map k.op ≫ (X K).presheaf.map j.op :=
      (congrArg (X K).presheaf.map h₁).trans ((X K).presheaf.map_comp k.op j.op)
    exact (actual_powered_denominator_section (grade K) (coordZ_grade K) (coordZpow20_grade K)
      (originalCobleGammaBranchPolynomialHomogeneous_grade K) V.val hD hZ).trans
        (ConcreteCategory.congr_hom h₂ a)
  have hSect : I.sections V.val = Ideal.span (Set.singleton c) := by
    let r := ((X K).presheaf.map j.op).hom
    calc
      I.sections V.val = I.ideal V := I.sections_eq_ideal V
      _ = (I.ideal (W K)).map r := (I.map_ideal hV).symm
      _ = (Ideal.span (Set.singleton (originalCobleGammaBinaryNativeAffA_P20 K))).map r :=
        congrArg (Ideal.map r) (original_Coble_Gamma_binary_A_old_ideal_eq_native_span K)
      _ = Ideal.span (Set.singleton c) :=
        (Ideal.map_span r (Set.singleton (originalCobleGammaBinaryNativeAffA_P20 K))).trans
          (congrArg Ideal.span ((Set.image_singleton (f := ⇑r)).trans
            (congrArg Set.singleton hEq.symm)))
  have hc : c ≠ 0 := by
    intro h
    apply original_Coble_Gamma_binary_A_native_P20_ne_zero K
    exact AlgebraicGeometry.map_injective_of_isIntegral (X K) j (hEq.symm.trans
      (h.trans (map_zero ((X K).presheaf.map j.op).hom).symm))
  exact ⟨negativeHomogeneousMultiplication_inj_on_actual_chart (grade K) (coordZpow20_grade K) hD
      (F K) (originalCobleGammaBranchPolynomialHomogeneous_grade K) (isRegular_iff_ne_zero.mpr hc),
    (negativeHomogeneousMultiplication_range_on_actual_chart (grade K) (coordZpow20_grade K) hD
      (F K) (originalCobleGammaBranchPolynomialHomogeneous_grade K)).trans
      (congrArg (fun J : Ideal Γ(X K,V.val) => (J : Set Γ(X K,V.val))) hSect.symm)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
