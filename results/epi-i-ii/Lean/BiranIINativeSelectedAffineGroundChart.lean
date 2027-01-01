import BiranIINativeEtaleChartGroundPushout
import EPIActualAffineSpecReadGlobalCoefficient
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
/-! The actual preimage affine chart of the original chosen Spec A
under the same field extension. Its coefficient ring is literally
Γ(Y,g⁻¹U); the étale coordinate comparison is the genuine affine
pushout, using the actual open chart ring readback. -/
namespace BiranII.NativeSelectedAffineGroundChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualAffineOpenSpecRingRead
open BiranII.NativeEtaleChartGroundPushout
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_selected_affine_ground_chart
    {k F A : Type u} [Field k] [Field F] [Algebra k F] [CommRing A] [Algebra k A]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of F))]
    (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F))))
    (v : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion v]
    (hv : v ≫ (X ↘ Spec (CommRingCat.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (U : X.Opens) (hU : v.opensRange = U) (hTop : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ v ⁻¹ᵁ U)
    (hAff : IsAffineOpen U)
    (φ : MvPolynomial (Fin 2) k →ₐ[k] A) (hφ : φ.toRingHom.Etale) :
    let B := Γ(Y,g ⁻¹ᵁ U)
    let _ : Algebra F B := ((Y.baseRingToStructurePresheaf F).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
    let e := actualAffineOpenSpecRead v U hU hTop
    let a : A →+* B := (g.app U).hom.comp e.symm.toRingHom
    ∃ φF : MvPolynomial (Fin 2) F →ₐ[F] B, φF.toRingHom.Etale ∧
      a.comp φ.toRingHom = φF.toRingHom.comp (MvPolynomial.map (algebraMap k F)) ∧
      (∀ c, φF (MvPolynomial.C c) = algebraMap F B c) ∧
      (∀ z : Γ(X,U), a (e z) = (g.app U).hom z) := by
  intro B algF e a
  let _ : Algebra F B := algF
  let _ : Algebra k Γ(X,U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  let _ : Algebra Γ(X,U) B := (g.app U).hom.toAlgebra
  let _ : Algebra k B := ((g.app U).hom.comp (algebraMap k Γ(X,U))).toAlgebra
  let _ : Algebra A B := a.toAlgebra
  let _ : IsScalarTower k F B :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U H.toCommSq
  have hRead (c : k) : e ((X.baseRingToStructurePresheaf k).app (op U) c) = algebraMap k A c := by
    change e (X.presheaf.map U.leTop.op
      ((X ↘ Spec (CommRingCat.of k)).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) = algebraMap k A c
    exact actual_affine_Spec_read_global_pulled_coefficient v (X ↘ Spec (CommRingCat.of k))
      U hU hTop (CommRingCat.ofHom (algebraMap k A)) hv c
  have hMap (z : Γ(X,U)) : a (e z) = (g.app U).hom z := by
    change (g.app U).hom (e.symm (e z)) = _
    rw [e.symm_apply_apply]
  let _ : IsScalarTower k A B := .of_algebraMap_eq fun c => by
    change (g.app U).hom ((X.baseRingToStructurePresheaf k).app (op U) c) = a (algebraMap k A c)
    rw [← hRead,hMap]
  let eR : CommRingCat.of Γ(X,U) ≅ CommRingCat.of A := e.toCommRingCatIso
  have hOrigin : IsPushout ((X.baseRingToStructurePresheaf k).app (op U))
      (CommRingCat.ofHom (algebraMap k F)) (g.app U)
      ((Y.baseRingToStructurePresheaf F).app (op (g ⁻¹ᵁ U))) :=
    (Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H hAff).flip
  have hSquare : IsPushout eR.hom (g.app U) (CommRingCat.ofHom a) (𝟙 (CommRingCat.of B)) :=
    IsPushout.of_horiz_isIso ⟨by ext z; exact hMap z⟩
  have hTopEq : (X.baseRingToStructurePresheaf k).app (op U) ≫ eR.hom =
      CommRingCat.ofHom (algebraMap k A) := by
    ext c
    exact hRead c
  have hBottomEq : (Y.baseRingToStructurePresheaf F).app (op (g ⁻¹ᵁ U)) ≫
      𝟙 (CommRingCat.of B) = CommRingCat.ofHom (algebraMap F B) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl
  have hBig := hOrigin.paste_horiz hSquare
  have hBig' : IsPushout (CommRingCat.ofHom (algebraMap k A))
      (CommRingCat.ofHom (algebraMap k F)) (CommRingCat.ofHom a)
      (CommRingCat.ofHom (algebraMap F B)) := by
    simpa only [hTopEq,hBottomEq] using hBig
  let _ : Algebra.IsPushout k A F B := CommRingCat.isPushout_iff_isPushout.mp hBig'
  obtain ⟨ψ,hψ,hcomm⟩ := actual_etale_chart_coordinate_ground_pushout (k := k) (F := F) (A := A) (B := B) φ hφ
  exact ⟨ψ,hψ,hcomm,fun c => MvPolynomial.algHom_C ψ c,hMap⟩
end
end BiranII.NativeSelectedAffineGroundChart
