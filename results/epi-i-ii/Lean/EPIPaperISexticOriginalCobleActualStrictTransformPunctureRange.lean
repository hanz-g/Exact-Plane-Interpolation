import EPIPaperISexticOriginalCobleActualStrictTransformBirational

/-! The true puncture in the original strict transform is exactly the
inverse image of the actual puncture in the original sextic. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance actualPunctureOpenImmersion :
    IsOpenImmersion (originalCoblePuncturedSexticToOld K).toImage :=
  originalCoblePuncturedSexticToActualStrictTransform_isOpenImmersion K

theorem originalCobleStrictTransformPuncture_range_eq :
    (originalCoblePuncturedSexticToOld K).toImage.opensRange =
      (originalCobleActualStrictTransformToCurve K) ⁻¹ᵁ originalCobleCurvePuncturedOpen K := by
  let i := originalCobleOldPuncturedLeg K
  let j := originalCobleActualStrictTransformInclusion K
  let v := (originalCoblePuncturedSexticToOld K).toImage
  let π := originalCobleGluedOldProjection K
  let q := literalSexticOriginalQuotientToPlane K
  let h := originalCobleActualStrictTransformToCurve K
  let U := originalCobleMarkedPlaneComplement K
  let _ : IsOpenImmersion i := (inferInstance : IsOpenImmersion (originalCobleOldPuncturedOpen K).ι)
  let H := originalCobleStrictTransformPuncture_isPullback K
  let e : OriginalCoblePuncturedSextic K ≅ pullback i j := H.isoPullback
  let p := pullback.snd i j
  let _ : IsOpenImmersion v := originalCoblePuncturedSexticToActualStrictTransform_isOpenImmersion K
  let _ : IsOpenImmersion p := (inferInstance : IsOpenImmersion (pullback.snd i j))
  have he : e.hom ≫ p = v := H.isoPullback_hom_snd
  have h₀ : v.opensRange = (e.hom ≫ p).opensRange := by
    apply Opens.ext
    exact congrArg (fun a : OriginalCoblePuncturedSextic K ⟶ OriginalCobleActualStrictTransform K =>
      Set.range a) he.symm
  have h₁ : v.opensRange = j ⁻¹ᵁ originalCobleOldPuncturedOpen K :=
    h₀.trans ((Scheme.Hom.opensRange_comp_of_isIso e.hom p).trans
      ((Scheme.Hom.opensRange_pullbackSnd i j).trans
        (congrArg (fun W : (OriginalCobleGluedOldArm K).Opens => j ⁻¹ᵁ W)
          (originalCobleOldPuncturedOpen K).opensRange_ι)))
  have h₂ : j ⁻¹ᵁ originalCobleOldPuncturedOpen K = h ⁻¹ᵁ originalCobleCurvePuncturedOpen K := by
    apply Opens.ext
    ext x
    change π (j x) ∈ U ↔ q (h x) ∈ U
    have hx : q (h x) = π (j x) :=
      (Scheme.Hom.comp_apply h q x).symm.trans
        ((congrArg (fun f : OriginalCobleActualStrictTransform K ⟶ originalPlane K => f x)
          (originalCobleActualStrictTransformToCurve_over_plane K)).trans (Scheme.Hom.comp_apply j π x))
    exact Iff.of_eq (congrArg (fun y : originalPlane K => y ∈ U) hx.symm)
  exact h₁.trans h₂

theorem originalCobleStrictTransform_single_fibre_off_marks
    (y : LiteralSexticQuotientProj K) (hy : y ∈ originalCobleCurvePuncturedOpen K) :
    ∃ z : OriginalCoblePuncturedSextic K, originalCoblePuncturedSexticToCurve K z = y ∧
      ∀ x : OriginalCobleActualStrictTransform K,
        originalCobleActualStrictTransformToCurve K x = y →
          x = (originalCoblePuncturedSexticToOld K).toImage z := by
  let h := originalCobleActualStrictTransformToCurve K
  let d := originalCoblePuncturedSexticToCurve K
  let v := (originalCoblePuncturedSexticToOld K).toImage
  let _ : IsOpenImmersion d := originalCoblePuncturedSexticToCurve_isOpenImmersion K
  let _ : IsOpenImmersion v := originalCoblePuncturedSexticToActualStrictTransform_isOpenImmersion K
  have hd : d.opensRange = originalCobleCurvePuncturedOpen K :=
    originalCoblePuncturedSexticToCurve_opensRange K
  obtain ⟨z,hz⟩ := Scheme.Hom.mem_opensRange.mp (hd.ge hy)
  refine ⟨z,hz,?_⟩
  intro x hx
  have hpre : x ∈ h ⁻¹ᵁ originalCobleCurvePuncturedOpen K := by
    change h x ∈ originalCobleCurvePuncturedOpen K
    exact hx.symm ▸ hy
  have hv : v.opensRange = h ⁻¹ᵁ originalCobleCurvePuncturedOpen K :=
    originalCobleStrictTransformPuncture_range_eq K
  obtain ⟨z',hz'⟩ := Scheme.Hom.mem_opensRange.mp (hv.ge hpre)
  have hRel (w : OriginalCoblePuncturedSextic K) : h (v w) = d w :=
    (Scheme.Hom.comp_apply v h w).symm.trans
      (congrArg (fun g : OriginalCoblePuncturedSextic K ⟶ LiteralSexticQuotientProj K => g w)
        (originalCobleActualStrictTransformToCurve_on_punctured K))
  have hzz' : d z' = d z :=
    (hRel z').symm.trans ((congrArg h hz').trans (hx.trans hz.symm))
  exact hz'.symm.trans (congrArg v (d.isOpenEmbedding.injective hzz'))

end EPIPaperISexticProj.E0AlgebraicSpecialization
