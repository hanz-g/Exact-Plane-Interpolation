import BiranIINativeGivenPhysicalAllRealConjugationInvariant
import BiranIINativeConjugateMarkedNefSpecialization

/-! Actual untwisted numerical detector transport on the SAME given physical
surface over the one common field. Every old real class is allowed; the
hInv premise is DISCHARGED by the actual algebraically closed model. The
same labelled exceptional classes are preserved individually. -/
namespace BiranII.NativeGivenPhysicalMarkedNefTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'

theorem actual_native_given_physical_marked_nef_transport
    (k₀ K : Type u) [Field k₀] [IsAlgClosed k₀] [Field K] [Algebra k₀ K]
    (σ : K ≃ₐ[k₀] K) {X P Z Z' : Scheme.{u}}
    (p₀ : X ⟶ Spec (CommRingCat.of k₀)) [QuasiCompact p₀] [QuasiSeparated p₀]
    (r : P ⟶ X) (πP : P ⟶ Spec (CommRingCat.of K))
    (H : IsPullback r πP p₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ K))))
    (τ : P ≅ P) (hτX : τ.hom ≫ r = r)
    (hτK : τ.hom ≫ πP = πP ≫ Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom))
    (B : Z' ≅ Z)
    (s : Z ⟶ Spec (CommRingCat.of K)) (s' : Z' ⟶ Spec (CommRingCat.of K))
    (q : Z ⟶ P) (q' : Z' ⟶ P)
    (hGround : B.hom ≫ s = s' ≫ Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom))
    (hBase : B.hom ≫ q = q' ≫ τ.hom) (hq' : q' ≫ πP = s')
    {ι : Type w} {Marks : ι → Type w'} [Fintype (Σ i, Marks i)]
    (E : (Σ i, Marks i) → LineBundleClass Z) (E' : (Σ i, Marks i) → LineBundleClass Z')
    (hE : ∀ a, LineBundleClass.pullback B.hom (E a) = E' a) :
    ∀ (D₀ : NativeRealPic P) (n : (Σ i, Marks i) → ℝ),
      let D : NativeRealPic Z := nativeRealPicPullback q D₀ +
        ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (E a)
      let D' : NativeRealPic Z' := nativeRealPicPullback q' D₀ +
        ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (E' a)
      ∀ (OldStrict : Prop) (InnerStrict : ι → Prop),
      (∀ {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of K))
        [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
        (f : C ⟶ Z) [IsClosedImmersion f],
        f ≫ s = p → topologicalKrullDim C = 1 →
        letI : C.Over (Spec (CommRingCat.of K)) := ⟨p⟩
        letI : IsProper (C ↘ Spec (CommRingCat.of K)) := inferInstanceAs (IsProper p)
        letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of K)) :=
          inferInstanceAs (RelativeDimensionLE 1 p)
        0 ≤ nativeRealCurveDegree K f D ∧
        (OldStrict → (∀ a, 0 < n a) → 0 < nativeRealCurveDegree K f D) ∧
        ∀ i : ι, InnerStrict i → nativeRealCurveDegree K f D = 0 →
          ∀ a : Marks i, nativeRealCurveDegree K f
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (E ⟨i,a⟩)) = 0) →
      ∀ {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of K))
        [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
        (f : C ⟶ Z') [IsClosedImmersion f],
        f ≫ s' = p → topologicalKrullDim C = 1 →
        letI : C.Over (Spec (CommRingCat.of K)) := ⟨p⟩
        letI : IsProper (C ↘ Spec (CommRingCat.of K)) := inferInstanceAs (IsProper p)
        letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of K)) :=
          inferInstanceAs (RelativeDimensionLE 1 p)
        0 ≤ nativeRealCurveDegree K f D' ∧
        (OldStrict → (∀ a, 0 < n a) → 0 < nativeRealCurveDegree K f D') ∧
        ∀ i : ι, InnerStrict i → nativeRealCurveDegree K f D' = 0 →
          ∀ a : Marks i, nativeRealCurveDegree K f
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (E' ⟨i,a⟩)) = 0 :=
  BiranII.NativeConjugateMarkedNefSpecialization.actual_native_conjugate_marked_nef_specialization
    K K σ.toRingEquiv B s s' q q' τ.hom πP hGround hBase hq' E E' hE
    (BiranII.NativeGivenPhysicalAllRealConjugationInvariant.actual_native_given_physical_all_real_conjugation_invariant
      k₀ K σ p₀ r πP H τ hτX hτK)

end
end BiranII.NativeGivenPhysicalMarkedNefTransport
