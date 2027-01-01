import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! The actual polynomial coefficient extension across a Cartesian
affine ground change. The new coordinate ring is the given ring B
with its actual pushout algebra maps, not a newly chosen chart. -/
namespace BiranII.NativeEtaleChartGroundPushout
open CategoryTheory CategoryTheory.Limits MvPolynomial
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem actual_etale_chart_coordinate_ground_pushout
    {k F A B : Type u} [Field k] [Field F] [Algebra k F]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra F B] [Algebra A B]
    [IsScalarTower k F B] [IsScalarTower k A B] [Algebra.IsPushout k A F B]
    (φ : MvPolynomial (Fin 2) k →ₐ[k] A) (hφ : φ.toRingHom.Etale) :
    ∃ φF : MvPolynomial (Fin 2) F →ₐ[F] B,
      φF.toRingHom.Etale ∧
      (algebraMap A B).comp φ.toRingHom =
        φF.toRingHom.comp (MvPolynomial.map (algebraMap k F)) := by
  let P := MvPolynomial (Fin 2) k
  let PF := MvPolynomial (Fin 2) F
  let ψ : PF →ₐ[F] B := MvPolynomial.aeval (fun j => algebraMap A B (φ (MvPolynomial.X j)))
  have hψ : (algebraMap A B).comp φ.toRingHom =
      ψ.toRingHom.comp (MvPolynomial.map (algebraMap k F)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change algebraMap A B (φ (MvPolynomial.C c)) =
        ψ (MvPolynomial.map (algebraMap k F) (MvPolynomial.C c))
      rw [MvPolynomial.map_C,MvPolynomial.algHom_C,MvPolynomial.algHom_C,
        ← IsScalarTower.algebraMap_apply k A B,← IsScalarTower.algebraMap_apply k F B]
    · intro j
      change algebraMap A B (φ (MvPolynomial.X j)) = ψ (MvPolynomial.map (algebraMap k F) (MvPolynomial.X j))
      rw [MvPolynomial.map_X,MvPolynomial.aeval_X]
  let f : CommRingCat.of k ⟶ CommRingCat.of P := CommRingCat.ofHom (algebraMap k P)
  let f' : CommRingCat.of F ⟶ CommRingCat.of PF := CommRingCat.ofHom (algebraMap F PF)
  let l : CommRingCat.of k ⟶ CommRingCat.of F := CommRingCat.ofHom (algebraMap k F)
  let m : CommRingCat.of P ⟶ CommRingCat.of PF := CommRingCat.ofHom (MvPolynomial.map (algebraMap k F))
  let v : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  let h : CommRingCat.of P ⟶ CommRingCat.of A := CommRingCat.ofHom φ.toRingHom
  let h' : CommRingCat.of PF ⟶ CommRingCat.of B := CommRingCat.ofHom ψ.toRingHom
  have hLeft : IsPushout f l m f' := by
    change IsPushout
      (CommRingCat.ofHom (algebraMap k P)) (CommRingCat.ofHom (algebraMap k F))
      (CommRingCat.ofHom (algebraMap P PF)) (CommRingCat.ofHom (algebraMap F PF))
    exact CommRingCat.isPushout_iff_isPushout.mpr (inferInstance : Algebra.IsPushout k P F PF)
  have hTop : f ≫ h = CommRingCat.ofHom (algebraMap k A) := by
    ext c
    exact φ.commutes c
  have hBottom : f' ≫ h' = CommRingCat.ofHom (algebraMap F B) := by
    ext c
    exact ψ.commutes c
  have hBig : IsPushout (f ≫ h) l v (f' ≫ h') := by
    rw [hTop,hBottom]
    exact CommRingCat.isPushout_iff_isPushout.mpr (inferInstance : Algebra.IsPushout k A F B)
  have hComm : h ≫ v = m ≫ h' := by
    apply CommRingCat.hom_ext
    exact hψ
  have hRight : IsPushout h m v h' := hBig.of_left hComm hLeft
  let PEt : MorphismProperty CommRingCat := RingHom.toMorphismProperty @RingHom.Etale
  have hStable : PEt.IsStableUnderCobaseChange :=
    (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff (P := @RingHom.Etale)).mpr
      RingHom.Etale.isStableUnderBaseChange
  have hEtF : PEt h' := hStable.of_isPushout hRight.flip hφ
  exact ⟨ψ,hEtF,hψ⟩
end
end BiranII.NativeEtaleChartGroundPushout
