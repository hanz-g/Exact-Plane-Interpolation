import BiranIINativeDncOptionModelSpecialization

/-! Typed fixed actual prime component witnesses for the original
DNC specialization. Each branch carries the actual scheme isomorphism,
ground map, all actual real class identities and exact detector zeros.
The direct original roster supplies these records together with
the original marked provenance; assembling their Option family before
all weights and curves is just typed witness packaging. -/
namespace BiranII.NativeDncPrimeBranchSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open BiranII.NativeOriginalGeometricGenericRealTensorCycle BiranII.NativeRealPrimeComponentDegree
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w w'

open BiranII.NativeGeometricGenericMarkedModelNefDetectors

open BiranII.NativeDncOptionModelSpecialization

structure NativeDncPrimeBranch (k : Type u) [Field k]
    {ι : Type w} {Marks : ι → Type w'} {P G Y : Scheme.{u}}
    (jPrime : P ⟶ G) (rPrime : P ⟶ Spec (CommRingCat.of k))
    (fY : G ⟶ Y)
    (Drel : NativeRealPic Y → (ι → ℝ) → ((Σ i, Marks i) → ℝ) → NativeRealPic G)
    (Hgen : (Σ i, Marks i) → LineBundleClass G) (b : Option ι) where
  model : Scheme.{u}
  ground : model ⟶ Spec (CommRingCat.of k)
  equiv : P ≅ model
  classAt : NativeRealPic Y → (ι → ℝ) → ((Σ i, Marks i) → ℝ) → NativeRealPic model
  ground_eq : equiv.hom ≫ ground = rPrime
  class_eq : ∀ D₀ nV nH, nativeRealPicPullback jPrime (Drel D₀ nV nH) =
    nativeRealPicPullback equiv.hom (classAt D₀ nV nH)
  base_zero : ∀ i : ι, b = some i → ∀ A : NativeRealPic Y,
    nativeRealPicPullback jPrime (nativeRealPicPullback fY A) = 0
  horizontal_zero : ∀ a : Σ i, Marks i, b ≠ some a.1 →
    nativeRealPicPullback jPrime ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Hgen a)) = 0

theorem actual_native_dnc_prime_branch_specialization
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
    let rPrime (b : Option ι) : (IPrime b).subscheme ⟶ Spec (CommRingCat.of k) :=
      (IPrime b).subschemeι ≫ pR₀ ≫ Spec.map (CommRingCat.ofHom e.toRingHom)
    ∀ (Drel : NativeRealPic Y → (ι → ℝ) → ((Σ i, Marks i) → ℝ) → NativeRealPic G)
      (Hgen : (Σ i, Marks i) → LineBundleClass G)
      (branch : ∀ b, NativeDncPrimeBranch k (jPrime b) (rPrime b) fY Drel Hgen b),
      ∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : (Σ i, Marks i) → ℝ),
        (∀ b, ActualNativeRealClosedCurveTest k (branch b).ground ((branch b).classAt D₀ nV nH)
          (fun x => 0 ≤ x)) →
        ∃ (hPJ : IsProper pJ) (hDJ : RelativeDimensionLE 1 pJ),
          letI : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨pJ⟩
          letI : IsProper (J.subscheme ↘ Spec (CommRingCat.of K)) := hPJ
          letI : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of K)) := hDJ
          let D := nativeRealPicPullback jA (Drel D₀ nV nH)
          0 ≤ nativeRealCurveDegree K (J.subschemeι ≫ jK) D ∧
          (ActualNativeRealClosedCurveTest k (branch none).ground ((branch none).classAt D₀ nV nH)
            (fun x => 0 < x) →
            nativeRealCurveDegree K (J.subschemeι ≫ jK) D = 0 →
            ∀ A : NativeRealPic Y,
              nativeRealCurveDegree K (J.subschemeι ≫ jK)
                (nativeRealPicPullback jA (nativeRealPicPullback fY A)) = 0) ∧
          (∀ (i : ι),
            ActualNativeRealClosedCurveTest k (branch (some i)).ground ((branch (some i)).classAt D₀ nV nH)
              (fun x => 0 < x) →
            nativeRealCurveDegree K (J.subschemeι ≫ jK) D = 0 →
            ∀ a : Marks i,
              nativeRealCurveDegree K (J.subschemeι ≫ jK)
                (nativeRealPicPullback jA ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Hgen ⟨i,a⟩))) = 0) := by
  intro kP aR aF aFK jK pK X₀ jR₀ pR₀ pJ jPrime rPrime Drel Hgen branch D₀ nV nH hNef
  exact actual_native_dnc_option_model_specialization R F K r jA fY hProj J hDim IPrime hUnion k e
    (fun b => (branch b).model) (fun b => (branch b).ground) (fun b => (branch b).equiv)
    (fun b => (branch b).ground_eq)
    (Drel D₀ nV nH) (fun b => (branch b).classAt D₀ nV nH) Hgen
    (fun b => (branch b).class_eq D₀ nV nH) hNef
    (fun i A => (branch (some i)).base_zero i rfl A)
    (fun a => (branch none).horizontal_zero a (by simp))
    (fun i a ha => (branch (some i)).horizontal_zero a
      (fun h => ha (Option.some.inj h).symm))

end
end BiranII.NativeDncPrimeBranchSpecialization
