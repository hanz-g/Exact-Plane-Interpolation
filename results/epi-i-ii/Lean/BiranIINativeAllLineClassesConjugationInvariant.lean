import BiranIINativeAffineSpreadClassNumericalInvariant
import TauCeti.AlgebraicGeometry.LineBundle.Limit

/-! The canonical k-fixed conjugation on the actual scalar extension
of the original model is chosen BEFORE any line class. Every
line class L on that scalar extension spreads by the genuine
old TauCeti line-bundle finite-type limit theorem. The actual
spread output is consumed by the already verified same-image,
same-fixed-curve degree comparison. Thus one τ preserves all
numerical curve degrees simultaneously, with no finite numerical
basis and no assumption that L itself descends to k. -/
namespace BiranII.NativeAllLineClassesConjugationInvariant
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_all_line_classes_conjugation_invariant
    (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (σ : K ≃ₐ[k] K) {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [QuasiCompact p] [QuasiSeparated p] :
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let s := Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)
    let Y := pullback g p
    let πK := pullback.fst g p
    let πX := pullback.snd g p
    ∃ τ : Y ≅ Y, τ.hom ≫ πK = πK ≫ s ∧ τ.hom ≫ πX = πX ∧
      ∀ L : LineBundleClass Y, ∀ {C : Scheme.{u}} [C.Over (Spec (.of K))]
        [IsProper (C ↘ Spec (.of K))] [RelativeDimensionLE 1 (C ↘ Spec (.of K))]
        (f : C ⟶ Y) (_hf : f ≫ πK = C ↘ Spec (.of K)),
        LineBundleClass.eulerDegree K (LineBundleClass.pullback f L) =
          LineBundleClass.eulerDegree K
            (LineBundleClass.pullback f (LineBundleClass.pullback τ.hom L)) := by
  classical
  intro g s Y πK πX
  have hsRing : CommRingCat.ofHom (algebraMap k K) ≫
      CommRingCat.ofHom σ.toRingEquiv.toRingHom = CommRingCat.ofHom (algebraMap k K) := by
    apply CommRingCat.hom_ext
    ext x
    exact σ.commutes x
  have hs : s ≫ g = g := by
    change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K)) = _
    rw [← Spec.map_comp,hsRing]
  have hY : πK ≫ g = πX ≫ p := pullback.condition
  let w : Y ⟶ Y := pullback.lift (πK ≫ s) πX (by rw [Category.assoc,hs,hY])
  have hwK : w ≫ πK = πK ≫ s := pullback.lift_fst _ _ _
  have hwX : w ≫ πX = πX := pullback.lift_snd _ _ _
  let _ : IsIso s := inferInstanceAs (IsIso (Spec.map σ.toRingEquiv.toCommRingCatIso.hom))
  have Houter : IsPullback (w ≫ πX) πK p (s ≫ g) := by
    rw [hwX,hs]
    exact (IsPullback.of_hasPullback g p).flip
  have Hw : IsPullback w πK πK s := Houter.of_right hwK (IsPullback.of_hasPullback g p).flip
  let _ : IsIso w := Hw.isIso_fst_of_isIso
  let _ : IsAffineHom g := inferInstanceAs
    (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  refine ⟨asIso w,hwK,hwX,?_⟩
  intro L C _ _ _ f hf
  obtain ⟨U,hAff,hFT,i,M,hSpread⟩ :=
    TauCeti.AlgebraicGeometry.exists_lineBundleClass_pullback_finiteType p g L
  let _ : IsAffineHom U.hom := hAff
  let _ : LocallyOfFiniteType U.hom := hFT
  exact BiranII.NativeAffineSpreadClassNumericalInvariant.actual_native_affine_spread_class_numerical_invariant
    k K σ p U i L M hSpread (asIso w) hwK hwX f hf

end
end BiranII.NativeAllLineClassesConjugationInvariant
