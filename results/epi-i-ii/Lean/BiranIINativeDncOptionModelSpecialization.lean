import BiranIINativeGeometricGenericMarkedModelNefDetectors

/-! Original II Proposition 2.1 specialization on the actual
original DNC Option roster: none is the old marked surface and
some i the actual own marked plane. Use exact native classes and
detector zeros on these fixed models. Pull the original relative
class to the same formal total, then the actual geometric generic
integral curve satisfies nonnegative degree and the strict-old
base and strict-inner own exceptional detector conclusions. No
generic marked-blowup identification or VG claim. -/
namespace BiranII.NativeDncOptionModelSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open BiranII.NativeOriginalGeometricGenericRealTensorCycle BiranII.NativeRealPrimeComponentDegree
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w w'

open BiranII.NativeGeometricGenericMarkedModelNefDetectors

theorem actual_native_dnc_option_model_specialization
    (R F K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAlgClosed (ResidueField R)]
    [Field F] [Algebra R F] [IsFractionRing R F] [CharZero F]
    [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    {X G Y : Scheme.{u}} (r : X ⟶ Spec (CommRingCat.of R)) [IsProper r]
    (jA : X ⟶ G) (fY : G ⟶ Y)
    (hProj : let aF := Spec.map (CommRingCat.ofHom (algebraMap R F))
      let _ : (pullback r aF).Over (Spec (CommRingCat.of F)) := ⟨pullback.snd r aF⟩
      (pullback r aF).IsProjectiveOver F)
    (J : (pullback (pullback.snd r (Spec.map (CommRingCat.ofHom (algebraMap R F))))
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))).IdealSheafData)
    [hIntJ : IsIntegral J.subscheme] (hDim : topologicalKrullDim J.subscheme ≤ 1)
    {ι : Type w} [Finite ι] {Marks : ι → Type w'}
    (IPrime : Option ι → (pullback r
      (Spec.map (CommRingCat.ofHom (algebraMap R (maximalIdeal R).ResidueField)))).IdealSheafData)
    (hUnion : (⨅ i, IPrime i) = ⊥)
    (k : Type u) [Field k] (e : k ≃+* (maximalIdeal R).ResidueField) :
    let kP := (maximalIdeal R).ResidueField
    let aR := Spec.map (CommRingCat.ofHom (algebraMap R kP))
    let aF := Spec.map (CommRingCat.ofHom (algebraMap R F))
    let aFK := Spec.map (CommRingCat.ofHom (algebraMap F K))
    let jK := pullback.fst (pullback.snd r aF) aFK ≫ pullback.fst r aF
    let pK := pullback.snd (pullback.snd r aF) aFK
    let _X₀ := pullback r aR
    let jR₀ := pullback.fst r aR
    let pR₀ := pullback.snd r aR
    let pJ := J.subschemeι ≫ pK
    let jPrime (b : Option ι) : (IPrime b).subscheme ⟶ G :=
      (IPrime b).subschemeι ≫ jR₀ ≫ jA
    ∀ (Model : Option ι → Scheme.{u}) (q : ∀ i, Model i ⟶ Spec (CommRingCat.of k))
      (v : ∀ i, (IPrime i).subscheme ≅ Model i),
      (∀ i, (v i).hom ≫ q i =
        (IPrime i).subschemeι ≫ pR₀ ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) →
      ∀ (Drel : NativeRealPic G) (Dmodel : ∀ i, NativeRealPic (Model i))
        (Hgen : (Σ i, Marks i) → LineBundleClass G),
        (∀ i, nativeRealPicPullback (jPrime i) Drel = nativeRealPicPullback (v i).hom (Dmodel i)) →
        (∀ i, ActualNativeRealClosedCurveTest k (q i) (Dmodel i) (fun x => 0 ≤ x)) →
        (∀ (i : ι) (A : NativeRealPic Y),
          nativeRealPicPullback (jPrime (some i)) (nativeRealPicPullback fY A) = 0) →
        (∀ a, nativeRealPicPullback (jPrime none) ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Hgen a)) = 0) →
        (∀ (i : ι) (a : Σ j, Marks j), a.1 ≠ i →
          nativeRealPicPullback (jPrime (some i)) ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Hgen a)) = 0) →
        ∃ (hPJ : IsProper pJ) (hDJ : RelativeDimensionLE 1 pJ),
          letI : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨pJ⟩
          letI : IsProper (J.subscheme ↘ Spec (CommRingCat.of K)) := hPJ
          letI : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of K)) := hDJ
          let D := nativeRealPicPullback jA Drel
          0 ≤ nativeRealCurveDegree K (J.subschemeι ≫ jK) D ∧
          (ActualNativeRealClosedCurveTest k (q none) (Dmodel none) (fun x => 0 < x) →
            nativeRealCurveDegree K (J.subschemeι ≫ jK) D = 0 →
            ∀ A : NativeRealPic Y,
              nativeRealCurveDegree K (J.subschemeι ≫ jK)
                (nativeRealPicPullback jA (nativeRealPicPullback fY A)) = 0) ∧
          (∀ (i : ι),
            ActualNativeRealClosedCurveTest k (q (some i)) (Dmodel (some i)) (fun x => 0 < x) →
            nativeRealCurveDegree K (J.subschemeι ≫ jK) D = 0 →
            ∀ a : Marks i,
              nativeRealCurveDegree K (J.subschemeι ≫ jK)
                (nativeRealPicPullback jA ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Hgen ⟨i,a⟩))) = 0) := by
  intro kP aR aF aFK jK pK X₀ jR₀ pR₀ pJ jPrime Model q v hGround Drel Dmodel Hgen
    hClass hNef hBaseZero hOldZero hForeignZero
  let D := nativeRealPicPullback jA Drel
  have hLift (b : Option ι) (A : NativeRealPic G) :
      nativeRealPicPullback ((IPrime b).subschemeι ≫ jR₀) (nativeRealPicPullback jA A) =
        nativeRealPicPullback (jPrime b) A := by
    calc
      _ = nativeRealPicPullback (((IPrime b).subschemeι ≫ jR₀) ≫ jA) A :=
        (congrArg (fun L : NativeRealPic G →ₗ[ℝ] NativeRealPic (IPrime b).subscheme => L A)
          (actual_native_real_pic_pullback_comp ((IPrime b).subschemeι ≫ jR₀) jA)).symm
      _ = _ := congrArg (fun g : (IPrime b).subscheme ⟶ G => nativeRealPicPullback g A)
        (Category.assoc _ _ _)
  have hClassFormal (b : Option ι) :
      nativeRealPicPullback ((IPrime b).subschemeι ≫ jR₀) D =
        nativeRealPicPullback (v b).hom (Dmodel b) :=
    (hLift b Drel).trans (hClass b)
  obtain ⟨hPJ,hDJ,hNonneg,hStrict⟩ :=
    actual_native_geometric_generic_marked_model_nef_detectors
      R F K r hProj J hDim IPrime hUnion k e Model q v hGround
      D Dmodel hClassFormal hNef
  refine ⟨hPJ,hDJ,?_⟩
  let _ : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨pJ⟩
  let _ : IsProper (J.subscheme ↘ Spec (CommRingCat.of K)) := hPJ
  let _ : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of K)) := hDJ
  refine ⟨hNonneg,?_,?_⟩
  · intro hStrictOld hZero A
    apply hStrict none (nativeRealPicPullback jA (nativeRealPicPullback fY A)) hStrictOld _ hZero
    intro i hi
    cases i with
    | none => exact (hi rfl).elim
    | some i => exact (hLift (some i) (nativeRealPicPullback fY A)).trans (hBaseZero i A)
  · intro i hStrictInner hZero a
    let E : NativeRealPic G := (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Hgen ⟨i,a⟩)
    apply hStrict (some i) (nativeRealPicPullback jA E) hStrictInner _ hZero
    intro j hj
    cases j with
    | none => exact (hLift none E).trans (hOldZero ⟨i,a⟩)
    | some j =>
      have hne : (⟨i,a⟩ : Σ b, Marks b).1 ≠ j :=
        fun he => hj (congrArg some he.symm)
      exact (hLift (some j) E).trans (hForeignZero j ⟨i,a⟩ hne)

end
end BiranII.NativeDncOptionModelSpecialization
