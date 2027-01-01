import BiranIINativeAffineConjugateCoefficientPoints
import BiranIINativeSpreadLineCurveConjugacy
import TauCeti.CategoryTheory.Comma.Over

/-! Consume the EXACT old TauCeti line-spread output: an actual
affine finite-type object U over Spec k, its actual Over point i,
an actual spread line class M, and the literal pullback equality
for L. The conjugate coefficient pair is constructed, not
assumed, from the actual affine point. The same original curve's
two line restrictions have equal degree. The σ-automorphism τ
may be chosen once independently of all spread lines; its
projections give uniqueness. No existential line spread is
asserted in this module. -/
namespace BiranII.NativeAffineSpreadClassNumericalInvariant
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Algebra TensorProduct
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_affine_spread_class_numerical_invariant
    (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (σ : K ≃ₐ[k] K) {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (U : Over (Spec (.of k))) [IsAffineHom U.hom] [LocallyOfFiniteType U.hom]
    (i : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ U)
    (L : LineBundleClass (pullback (Spec.map (CommRingCat.ofHom (algebraMap k K))) p))
    (M : LineBundleClass (pullback U.hom p))
    (hSpread : LineBundleClass.pullback ((Over.pullback p).map i).left M = L) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let s := Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)
    let Y := pullback g p
    let πK := pullback.fst g p
    let πX := pullback.snd g p
    ∀ (τ : Y ≅ Y) (_hτK : τ.hom ≫ πK = πK ≫ s) (_hτX : τ.hom ≫ πX = πX),
      ∀ {C : Scheme.{u}} [C.Over (Spec (.of K))]
        [IsProper (C ↘ Spec (.of K))] [RelativeDimensionLE 1 (C ↘ Spec (.of K))]
        (f : C ⟶ Y) (_hf : f ≫ πK = C ↘ Spec (.of K)),
        LineBundleClass.eulerDegree K (LineBundleClass.pullback f L) =
          LineBundleClass.eulerDegree K
            (LineBundleClass.pullback f (LineBundleClass.pullback τ.hom L)) := by
  classical
  intro g s Y πK πX τ hτK hτX C _ _ _ f hf
  let _ : IsAffine U.left := isAffine_of_isAffineHom U.hom
  have hu : i.left ≫ U.hom = g := Over.w i
  let A := Γ(U.left, ⊤)
  let κ : CommRingCat.of k ⟶ A := Spec.preimage (U.left.isoSpec.inv ≫ U.hom)
  let _ : Algebra k A := κ.hom.toAlgebra
  obtain ⟨φ,_hBFT,_hBD,_hDFT,hDN,hDD,_hDC,_hSpec,_hKer,u₀,u₁,γ,_hγ,hGround,hPoint₀,hPoint₁⟩ :=
    BiranII.NativeAffineConjugateCoefficientPoints.actual_native_affine_conjugate_coefficient_points
      k K σ U.hom i.left hu
  let D := K ⊗[k] φ.range
  let _ : IsDomain D := hDD
  let _ : IsNoetherianRing D := hDN
  obtain ⟨τ',j,hτ'K,hτ'X,hjU,hjX,hLine⟩ :=
    BiranII.NativeSpreadLineCurveConjugacy.actual_native_spread_line_curve_conjugacy
      k K D σ p U.hom i.left hu u₀ u₁ γ hGround hPoint₀ hPoint₁
  have hτ : τ'.hom = τ.hom := by
    apply pullback.hom_ext
    · exact hτ'K.trans hτK.symm
    · exact hτ'X.trans hτX.symm
  have hComm : (pullback.fst g p ≫ i.left) ≫ U.hom = pullback.snd g p ≫ p := by
    rw [Category.assoc,hu,pullback.condition]
  let j₀ : Y ⟶ pullback U.hom p :=
    pullback.lift (pullback.fst g p ≫ i.left) (pullback.snd g p) hComm
  have hMap : ((Over.pullback p).map i).left = j₀ := by
    rfl
  have hJ₀ : j = j₀ := by
    apply pullback.hom_ext
    · have h₀ : j₀ ≫ pullback.fst U.hom p = pullback.fst g p ≫ i.left :=
        pullback.lift_fst _ _ _
      exact hjU.trans h₀.symm
    · have h₁ : j₀ ≫ pullback.snd U.hom p = pullback.snd g p :=
        pullback.lift_snd _ _ _
      exact hjX.trans h₁.symm
  have hJ : j = ((Over.pullback p).map i).left := hJ₀.trans hMap.symm
  have hDegree := hLine M f hf
  rw [hJ,hSpread,hτ] at hDegree
  exact hDegree

end
end BiranII.NativeAffineSpreadClassNumericalInvariant
