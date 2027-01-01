import BiranIINativeSimultaneousPulledSectionFrame
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Tower
/-! The section basis and its pullback reduce scalar extension to the pushout of the affine
rings. -/
namespace BiranII.NativeAffineFramedScalarSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativePullbackSections
open BiranII.NativePulledSectionBasis
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_affine_framed_scalar_sections
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of L))]
    (g : Y ⟶ X) (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (H : IsPullback g (Y ↘ Spec (CommRingCat.of L)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι) :
    let _ : Module k Γ(M,U) := sectionsBaseModule k M U
    let _ : Module L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) :=
      sectionsBaseModule L ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U)
    ∃ E : L ⊗[k] Γ(M,U) ≃ₗ[L] Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U),
      ∀ (a : L) (s : Γ(M,U)), E (a ⊗ₜ[k] s) = a • actualNativePullSection g M U s := by
  intro modK modL
  let _ : Module k Γ(M,U) := modK
  let _ : Module L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) := modL
  let V := g ⁻¹ᵁ U
  let N := (Scheme.Modules.pullback g).obj M
  let A : Type u := Γ(X,U)
  let B : Type u := Γ(Y,V)
  let _ : Algebra k A := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  let _ : Algebra L B := ((Y.baseRingToStructurePresheaf L).app (op V)).hom.toAlgebra
  let _ : Algebra A B := (g.app U).hom.toAlgebra
  let _ : Algebra k B := ((g.app U).hom.comp (algebraMap k A)).toAlgebra
  let _ : IsScalarTower k A B := .of_algebraMap_eq' rfl
  let _ : IsScalarTower k L B :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U H.toCommSq
  let _ : Algebra.IsPushout k L A B :=
    CommRingCat.isPushout_iff_isPushout.mp
      (Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H hU)
  obtain ⟨s,hs⟩ := actual_native_open_frame_has_simultaneous_pulled_basis U M e
  let t : Γ(N,V) := actualNativePullSection g M U s
  have hS : NativeSectionBasis M U s :=
    (actual_native_open_pulled_basis_iff U U le_rfl M s).mp (hs U.ι)
  have hT : NativeSectionBasis N V t := hs g
  let f₀ : A →ₗ[k] Γ(M,U) := {
    toFun := fun a => a • s
    map_add' := fun a b => add_smul a b s
    map_smul' := fun a b => by
      change ((algebraMap k A a) * b) • s = (algebraMap k A a) • (b • s)
      exact mul_smul _ _ _ }
  let f₁ : B →ₗ[L] Γ(N,V) := {
    toFun := fun a => a • t
    map_add' := fun a b => add_smul a b t
    map_smul' := fun a b => by
      change ((algebraMap L B a) * b) • t = (algebraMap L B a) • (b • t)
      exact mul_smul _ _ _ }
  let E₀ : A ≃ₗ[k] Γ(M,U) := LinearEquiv.ofBijective f₀ hS
  let E₁ : B ≃ₗ[L] Γ(N,V) := LinearEquiv.ofBijective f₁ hT
  let eR : L ⊗[k] A ≃ₐ[L] B := Algebra.IsPushout.equiv k L A B
  let E : L ⊗[k] Γ(M,U) ≃ₗ[L] Γ(N,V) :=
    ((E₀.symm.baseChange k L Γ(M,U) A).trans eR.toLinearEquiv).trans E₁
  refine ⟨E,?_⟩
  intro a x
  obtain ⟨c,rfl⟩ := E₀.surjective x
  have hEval : E (a ⊗ₜ[k] E₀ c) = E₁ (eR (a ⊗ₜ[k] c)) := by
    simp only [E,LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul,
      LinearEquiv.symm_apply_apply,AlgEquiv.toLinearEquiv_apply]
  have hRing : eR (a ⊗ₜ[k] c) = (algebraMap L B a) * (g.app U).hom c :=
    Algebra.IsPushout.equiv_tmul k L A B a c
  rw [hEval,hRing]
  change ((algebraMap L B a) * (g.app U).hom c) • t =
    (algebraMap L B a) • actualNativePullSection g M U (c • s)
  rw [mul_smul,actualNativePullSection_mul]

end
end BiranII.NativeAffineFramedScalarSections
