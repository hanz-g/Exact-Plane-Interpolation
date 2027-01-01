import EPIPaperISexticOriginalCoblePlaneSexticPowerIdealFrame
import EPIPaperISexticOriginalCoblePulledSexticPowerFramedData
import EPIActualNativeRegularIdealPullbackAtlases
import EPIActualNativeDoubleProductImage

/-! Compare the two genuine old ideal-times insertions with the
literal F^q map into the same original pulled twist. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open EPI.ActualNativeRegularIdealPullback EPI.ActualRegularPrincipalPullback
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeDoubleProductImage
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev X := OriginalCobleGluedOldArm K
private abbrev p := originalCobleGluedOldProjection K
private abbrev Q := (literalSexticOriginalQuotientToPlane K).ker
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K

abbrev originalCobleOldNativePulledTwistInt (n : ℤ) : (X K).Modules :=
  (pullback (p K)).obj (Proj.twistingSheaf (planeGrade K) n)

abbrev originalCobleOldNativePulledSexticPower (q e : ℕ) :
    originalCobleOldNativePulledTwistInt K (e : ℤ) ⟶
      originalCobleOldNativePulledTwistInt K ((e : ℤ) + ((6*q : ℕ) : ℤ)) :=
  (pullback (p K)).map (originalCoblePlaneSexticPowerMul K q (e : ℤ))

private theorem principal_and_regular_on_smaller
    {Y : Scheme.{u}} (I : Y.IdealSheafData) (U V : Y.affineOpens) (hVU : V.val ≤ U.val)
    (a : Γ(Y,U.val)) (ha : IsSMulRegular Γ(Y,U.val) a)
    (hI : I.ideal U = Ideal.span (Set.singleton a)) :
    ∃ b : Γ(Y,V.val), IsRegular b ∧ I.ideal V = Ideal.span (Set.singleton b) := by
  have hId : V.val ≤ (𝟙 Y : Y ⟶ Y) ⁻¹ᵁ U.val := hVU
  let b : Γ(Y,V.val) := (𝟙 Y : Y ⟶ Y).appLE U.val V.val hId a
  have hP : I.ideal V = Ideal.span (Set.singleton b) :=
    (congrArg (fun E : Y.IdealSheafData => E.ideal V) (comap_id I)).symm.trans
      (actual_principal_ideal_comap_on_smaller_affine (𝟙 Y) I U V hId a hI)
  obtain ⟨c,hc,hcI⟩ := regularPrincipal_affine_shrink I U V hVU a ha hI
  exact ⟨b,regular_of_regular_mem_principal hc
    ((congrArg (fun E : Ideal Γ(Y,V.val) => c ∈ E) hP).mp hcI),hP⟩

private theorem old_same_sextic_power_on_affine (q : ℕ) (i : Fin 3)
    (V : (X K).affineOpens)
    (hV : V.val ≤ (p K) ⁻¹ᵁ (originalCobleSexticPowerAffineOpen K i).val) :
    (((J K)^(2*q)) * ((D K)^q)).ideal V =
      Ideal.span (Set.singleton ((p K).appLE (originalCobleSexticPowerAffineOpen K i).val
        V.val hV (originalCoblePlaneSexticPowerChartCoefficient K q i))) := by
  have hEq : ((Q K)^q).comap (p K) = ((J K)^(2*q)) * ((D K)^q) := by
    rw [comap_pow,originalCobleOld_total_sextic_eq_exceptional_sq_strict K,mul_pow,pow_mul]
  exact (congrArg (fun E : (X K).IdealSheafData => E.ideal V) hEq).symm.trans
    (actual_principal_ideal_comap_on_smaller_affine (p K) ((Q K)^q)
      (originalCobleSexticPowerAffineOpen K i) V hV
      (originalCoblePlaneSexticPowerChartCoefficient K q i)
      (originalCoblePlaneSexticIdealPower_on_actual_standard_open K q i))

theorem originalCobleOldSexticPower_has_actual_common_image (q e : ℕ) :
    HasCofinalCommonDoubleProductImage ((J K)^(2*q)) ((D K)^q)
      (originalCobleOldNativePulledSexticPower K q e) := by
  intro T x
  let y := (p K) x.val
  have hy : y ∈ ⨆ i : Fin 3, originalCobleSexticPowerFrameOpen K i :=
    (literalSexticOriginalPlane_standardCover K).ge (Opens.mem_top y)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
  let U := originalCobleSexticPowerAffineOpen K i
  obtain ⟨A,hxA,a,hA⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K x.val
  obtain ⟨B,hxB,b,hb,hB⟩ := originalCobleOldStrictTransform_regular_principal_everywhere K x.val
  have hBq : ((D K)^q).ideal B = Ideal.span (Set.singleton (b^q)) := by
    change ((D K).ideal B)^q = _
    rw [hB]
    exact Ideal.span_singleton_pow b q
  let V₀ := T ⊓ ((p K) ⁻¹ᵁ U.val)
  let V₁ := V₀ ⊓ A.val
  let V₂ := V₁ ⊓ B.val
  have hxV : x.val ∈ V₂ := ⟨⟨⟨x.property,(Scheme.Hom.mem_preimage (p K)).mpr hi⟩,hxA⟩,hxB⟩
  obtain ⟨V,hVa,hxV',hSub⟩ := exists_isAffineOpen_mem_and_subset hxV
  let F : (X K).affineOpens := ⟨V,hVa⟩
  have hF₁ : F.val ≤ V₁ := hSub.trans inf_le_left
  have hF₀ : F.val ≤ V₀ := hF₁.trans inf_le_left
  have hFP : F.val ≤ (p K) ⁻¹ᵁ U.val := hF₀.trans inf_le_right
  have hFT : F.val ≤ T := hF₀.trans inf_le_left
  obtain ⟨aF,haF,hJa⟩ := principal_and_regular_on_smaller ((J K)^(2*q)) A F
    (hF₁.trans inf_le_right) (a^(2*q)) (hA (2*q)).1 (hA (2*q)).2
  obtain ⟨bF,hbF,hDb⟩ := principal_and_regular_on_smaller ((D K)^q) B F
    (hSub.trans inf_le_right) (b^q) (IsRegular.pow q hb).left hBq
  let c : Γ(X K,F.val) := (p K).appLE U.val F.val hFP
    (originalCoblePlaneSexticPowerChartCoefficient K q i)
  let frames := originalCoblePulledSexticPowerFramedData K (p K) q e i F.val hFP
  exact ⟨F,hFT,hxV',aF,bF,c,frames.targetFrame,frames.sourceFrame,haF,hbF,hJa,hDb,
    old_same_sextic_power_on_affine K q i F hFP,frames.coefficient⟩

theorem originalCobleOldDoubleProduct_iso_via_actual_sextic_power (q e : ℕ) :
    ∃ f : product ((D K)^q) (product ((J K)^(2*q))
        (originalCobleOldNativePulledTwistInt K ((e : ℤ) + ((6*q : ℕ) : ℤ)))) ≅
        originalCobleOldNativePulledTwistInt K (e : ℤ),
      f.hom ≫ originalCobleOldNativePulledSexticPower K q e =
        doubleProductι ((J K)^(2*q)) ((D K)^q) _ :=
  native_double_product_iso_of_cofinal_common_image ((J K)^(2*q)) ((D K)^q)
    (originalCobleOldNativePulledSexticPower K q e)
    (originalCobleOldSexticPower_has_actual_common_image K q e)

end EPIPaperISexticProj.E0AlgebraicSpecialization
