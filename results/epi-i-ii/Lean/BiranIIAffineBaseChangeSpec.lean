import BiranIIAffineBaseChangeEquiv
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Affine scheme pullback for one localized Rees chart; both genuine
projections recorded.  Gluing over the Proj open cover is separate. -/
namespace BiranII
open AlgebraicGeometry CategoryTheory Limits TensorProduct
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (a s : A)

abbrev affineChartBaseTensor :=
  affineChartRing I a ⊗[A] Localization.Away s

def affineChartBaseTensorToSource :
    affineChartBaseTensor I a s ≃ₐ[affineChartRing I a] affineChartChangeSource I a s :=
  IsLocalization.algEquiv (Submonoid.powers (algebraMap A (affineChartRing I a) s))
    (affineChartBaseTensor I a s) (affineChartChangeSource I a s)

private theorem affineChartBaseTensorToSource_right (z : Localization.Away s) :
    affineChartBaseTensorToSource I a s
      (Algebra.TensorProduct.includeRight (R := A) (A := affineChartRing I a) z) =
    affineChartChangeSourceBase I a s z := by
  let C := affineChartRing I a
  let S := Localization.Away s
  let T := affineChartChangeSource I a s
  let X := affineChartBaseTensor I a s
  let e := affineChartBaseTensorToSource I a s
  let ι : S →ₐ[A] X := Algebra.TensorProduct.includeRight
  have H : e.toRingEquiv.toRingHom.comp ι.toRingHom = affineChartChangeSourceBase I a s := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply RingHom.ext
    intro x
    change e (ι (algebraMap A S x)) =
      affineChartChangeSourceBase I a s (algebraMap A S x)
    rw [ι.commutes, IsScalarTower.algebraMap_apply A C X, e.commutes,
      affineChartChangeSourceBase_apply I a s]
    rfl
  exact RingHom.congr_fun H z

variable [IsDomain A] (ha : a ∈ I) (ha0 : a ≠ 0) (hs0 : s ≠ 0)

def affineChartBaseTensorToTarget :
    affineChartBaseTensor I a s ≃+* affineChartChangeTarget I a s :=
  (affineChartBaseTensorToSource I a s).toRingEquiv.trans
    (affineChartChange_equiv I a s ha ha0 hs0).toRingEquiv

theorem affineChartBaseTensorToTarget_left (x : affineChartRing I a) :
    affineChartBaseTensorToTarget I a s ha ha0 hs0
      (algebraMap (affineChartRing I a) (affineChartBaseTensor I a s) x) =
    affineChartChange_oldToTarget I a s ha ha0 hs0 x := by
  change affineChartChange_equiv I a s ha ha0 hs0
    (affineChartBaseTensorToSource I a s
      (algebraMap (affineChartRing I a) (affineChartBaseTensor I a s) x)) = _
  rw [(affineChartBaseTensorToSource I a s).commutes, affineChartChange_equiv_apply_old]

theorem affineChartBaseTensorToTarget_right (z : Localization.Away s) :
    affineChartBaseTensorToTarget I a s ha ha0 hs0
      (Algebra.TensorProduct.includeRight (R := A) (A := affineChartRing I a) z) =
    algebraMap (Localization.Away s) (affineChartChangeTarget I a s) z := by
  change affineChartChange_equiv I a s ha ha0 hs0
    (affineChartBaseTensorToSource I a s
      (Algebra.TensorProduct.includeRight (R := A) (A := affineChartRing I a) z)) = _
  rw [affineChartBaseTensorToSource_right]
  exact (affineChartChange_equiv I a s ha ha0 hs0).commutes z

/-- The Spec comparison and its projections are proved with opaque generic
affine rings, avoiding reduction of the full concrete chart at each rewrite. -/
def chartTensorSpecComparison {R C L Q : Type u} [CommRing R] [CommRing C] [CommRing L]
    [CommRing Q] [Algebra R C] [Algebra R L] (e : (C ⊗[R] L) ≃+* Q) :
    Spec (.of Q) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R C)))
        (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
  Scheme.Spec.mapIso e.toCommRingCatIso.op ≪≫ (pullbackSpecIso R C L).symm

theorem chartTensorSpecComparison_fst {R C L Q : Type u} [CommRing R] [CommRing C]
    [CommRing L] [CommRing Q] [Algebra R C] [Algebra R L] (e : (C ⊗[R] L) ≃+* Q) :
    (chartTensorSpecComparison e).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap C (C ⊗[R] L)))) := by
  rw [chartTensorSpecComparison, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    pullbackSpecIso_inv_fst']
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap C (C ⊗[R] L))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem chartTensorSpecComparison_snd {R C L Q : Type u} [CommRing R] [CommRing C]
    [CommRing L] [CommRing Q] [Algebra R C] [Algebra R L] (e : (C ⊗[R] L) ≃+* Q) :
    (chartTensorSpecComparison e).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := L)).toRingHom)) := by
  rw [chartTensorSpecComparison, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    pullbackSpecIso_inv_snd]
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := L)).toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

def affineChartBaseChangeSpecIso :
    Spec (.of (affineChartChangeTarget I a s)) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap A (affineChartRing I a))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s)))) :=
  chartTensorSpecComparison (affineChartBaseTensorToTarget I a s ha ha0 hs0)

theorem affineChartBaseChangeSpecIso_fst :
    (affineChartBaseChangeSpecIso I a s ha ha0 hs0).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (affineChartChange_oldToTarget I a s ha ha0 hs0).toRingHom) := by
  refine (chartTensorSpecComparison_fst (affineChartBaseTensorToTarget I a s ha ha0 hs0)).trans ?_
  exact congrArg (fun g : affineChartRing I a →+* affineChartChangeTarget I a s =>
    Spec.map (CommRingCat.ofHom g))
      (RingHom.ext (affineChartBaseTensorToTarget_left I a s ha ha0 hs0))

theorem affineChartBaseChangeSpecIso_snd :
    (affineChartBaseChangeSpecIso I a s ha ha0 hs0).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away s) (affineChartChangeTarget I a s))) := by
  refine (chartTensorSpecComparison_snd (affineChartBaseTensorToTarget I a s ha ha0 hs0)).trans ?_
  exact congrArg (fun g : Localization.Away s →+* affineChartChangeTarget I a s =>
    Spec.map (CommRingCat.ofHom g))
      (RingHom.ext (affineChartBaseTensorToTarget_right I a s ha ha0 hs0))

end
end BiranII
