import BiranIINativeAllRealClassesConjugationInvariant
import BiranIINativeRealPicardCurveReadback

/-! The scalar-conjugation invariant for every old real class transfers
to the SAME physical given Cartesian surface. Its actual given τ, not a
new chosen model automorphism, is forced by the two original projections. -/
namespace BiranII.NativeGivenPhysicalAllRealConjugationInvariant
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_given_physical_all_real_conjugation_invariant
    (k₀ K : Type u) [Field k₀] [IsAlgClosed k₀] [Field K] [Algebra k₀ K]
    (σ : K ≃ₐ[k₀] K) {X P : Scheme.{u}}
    (p₀ : X ⟶ Spec (CommRingCat.of k₀)) [QuasiCompact p₀] [QuasiSeparated p₀]
    (r : P ⟶ X) (s : P ⟶ Spec (CommRingCat.of K))
    (H : IsPullback r s p₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ K))))
    (τ : P ≅ P) (hτX : τ.hom ≫ r = r)
    (hτK : τ.hom ≫ s = s ≫ Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)) :
    ∀ {C : Scheme.{u}} [C.Over (Spec (CommRingCat.of K))] [IsIntegral C]
      [IsProper (C ↘ Spec (CommRingCat.of K))]
      [RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of K))]
      (f : C ⟶ P), f ≫ s = (C ↘ Spec (CommRingCat.of K)) →
      ∀ D : NativeRealPic P, nativeRealCurveDegree K f D =
        nativeRealCurveDegree K f (nativeRealPicPullback τ.hom D) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap k₀ K))
  let aσ := Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)
  let Y : Scheme.{u} := pullback a p₀
  let πK : Y ⟶ Spec (CommRingCat.of K) := pullback.fst a p₀
  let πX : Y ⟶ X := pullback.snd a p₀
  let e : P ≅ Y := H.flip.isoPullback
  have heK : e.hom ≫ πK = s := H.flip.isoPullback_hom_fst
  have heX : e.hom ≫ πX = r := H.flip.isoPullback_hom_snd
  obtain ⟨θ,hθK,hθX,hInvariant⟩ :=
    BiranII.NativeAllRealClassesConjugationInvariant.actual_native_all_real_classes_conjugation_invariant
      k₀ K σ p₀
  have hComp : e.hom ≫ θ.hom = τ.hom ≫ e.hom := by
    apply pullback.hom_ext
    · calc
        _ = e.hom ≫ (θ.hom ≫ πK) := Category.assoc _ _ _
        _ = e.hom ≫ (πK ≫ aσ) := congrArg (fun f => e.hom ≫ f) hθK
        _ = (e.hom ≫ πK) ≫ aσ := (Category.assoc _ _ _).symm
        _ = s ≫ aσ := congrArg (· ≫ aσ) heK
        _ = τ.hom ≫ s := hτK.symm
        _ = τ.hom ≫ (e.hom ≫ πK) := congrArg (fun f => τ.hom ≫ f) heK.symm
        _ = _ := (Category.assoc _ _ _).symm
    · calc
        _ = e.hom ≫ (θ.hom ≫ πX) := Category.assoc _ _ _
        _ = e.hom ≫ πX := congrArg (fun f => e.hom ≫ f) hθX
        _ = r := heX
        _ = τ.hom ≫ r := hτX.symm
        _ = τ.hom ≫ (e.hom ≫ πX) := congrArg (fun f => τ.hom ≫ f) heX.symm
        _ = _ := (Category.assoc _ _ _).symm
  intro C _ _ _ _ f hf D
  have hGround : (f ≫ e.hom) ≫ πK = (C ↘ Spec (CommRingCat.of K)) :=
    (Category.assoc _ _ _).trans ((congrArg (fun z => f ≫ z) heK).trans hf)
  have hLeft : (f ≫ e.hom) ≫ e.inv = f := by
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hRight : ((f ≫ e.hom) ≫ θ.hom) ≫ e.inv = f ≫ τ.hom := by
    calc
      _ = (f ≫ (e.hom ≫ θ.hom)) ≫ e.inv :=
        congrArg (· ≫ e.inv) (Category.assoc _ _ _)
      _ = (f ≫ (τ.hom ≫ e.hom)) ≫ e.inv :=
        congrArg (fun z => (f ≫ z) ≫ e.inv) hComp
      _ = ((f ≫ τ.hom) ≫ e.hom) ≫ e.inv :=
        congrArg (· ≫ e.inv) (Category.assoc _ _ _).symm
      _ = _ := by simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  calc
    nativeRealCurveDegree K f D =
        nativeRealCurveDegree K ((f ≫ e.hom) ≫ e.inv) D :=
      congrArg (fun z : C ⟶ P => nativeRealCurveDegree K z D) hLeft.symm
    _ = nativeRealCurveDegree K (f ≫ e.hom) (nativeRealPicPullback e.inv D) :=
      (actual_native_real_curve_degree_pullback K (f ≫ e.hom) e.inv D).symm
    _ = nativeRealCurveDegree K (f ≫ e.hom)
        (nativeRealPicPullback θ.hom (nativeRealPicPullback e.inv D)) :=
      hInvariant (f ≫ e.hom) hGround (nativeRealPicPullback e.inv D)
    _ = nativeRealCurveDegree K ((f ≫ e.hom) ≫ θ.hom) (nativeRealPicPullback e.inv D) :=
      actual_native_real_curve_degree_pullback K (f ≫ e.hom) θ.hom (nativeRealPicPullback e.inv D)
    _ = nativeRealCurveDegree K (((f ≫ e.hom) ≫ θ.hom) ≫ e.inv) D :=
      actual_native_real_curve_degree_pullback K ((f ≫ e.hom) ≫ θ.hom) e.inv D
    _ = nativeRealCurveDegree K (f ≫ τ.hom) D :=
      congrArg (fun z : C ⟶ P => nativeRealCurveDegree K z D) hRight
    _ = nativeRealCurveDegree K f (nativeRealPicPullback τ.hom D) :=
      (actual_native_real_curve_degree_pullback K f τ.hom D).symm

end
end BiranII.NativeGivenPhysicalAllRealConjugationInvariant
