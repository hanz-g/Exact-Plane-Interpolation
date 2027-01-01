import BiranIINativeAllLineClassesConjugationInvariant
import BiranIINativeRealLineDegreeConjugation

/-! Actual scalar extension of a single model. One native semilinear
scheme automorphism simultaneously fixes the numerical curve degree of
EVERY real Picard class, on EVERY actual proper integral curve. The
integral claim uses genuine finite-type line-bundle spread, not a finite
numerical basis or assumption that the arbitrary class itself descends.
The exact real extension uses the actual native Picard tensor.
-/
namespace BiranII.NativeAllRealClassesConjugationInvariant
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_all_real_classes_conjugation_invariant
    (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (σ : K ≃ₐ[k] K) {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [QuasiCompact p] [QuasiSeparated p] :
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let s := Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)
    let Y := pullback g p
    let πK := pullback.fst g p
    let πX := pullback.snd g p
    ∃ τ : Y ≅ Y, τ.hom ≫ πK = πK ≫ s ∧ τ.hom ≫ πX = πX ∧
      ∀ {C : Scheme.{u}} [C.Over (Spec (.of K))] [IsIntegral C]
        [IsProper (C ↘ Spec (.of K))] [RelativeDimensionLE 1 (C ↘ Spec (.of K))]
        (f : C ⟶ Y) (_hf : f ≫ πK = C ↘ Spec (.of K)),
        ∀ D : NativeRealPic Y, nativeRealCurveDegree K f D =
          nativeRealCurveDegree K f (nativeRealPicPullback τ.hom D) := by
  intro g s Y πK πX
  obtain ⟨τ,hK,hX,hLines⟩ :=
    BiranII.NativeAllLineClassesConjugationInvariant.actual_native_all_line_classes_conjugation_invariant
      k K σ p
  refine ⟨τ,hK,hX,?_⟩
  intro C _ _ _ _ f hf
  exact BiranII.NativeRealLineDegreeConjugation.actual_native_real_line_degree_conjugation
    K f τ.hom (fun L => hLines L f hf)

end
end BiranII.NativeAllRealClassesConjugationInvariant
