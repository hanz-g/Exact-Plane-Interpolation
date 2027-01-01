import EPIPaperICommonApplicationPrimitiveOnFibre

/-! Nonvanishing of the global section space descends through any flat affine base change. No descent of a chosen vector or faithful flatness is needed. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {Y X : Scheme.{u}} [X.Over (Spec (.of S))]
    (π : Y ⟶ Spec (.of R)) [IsProper π]
    {q : X ⟶ Y} (a : IsPullback q (X ↘ Spec (.of S)) π
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (M : InvertibleSheaf Y) {E : InvertibleSheaf X}
    (j : (Scheme.Modules.pullback q).obj M.obj ≅ E.obj)

include a j in
theorem nonzero_before_base_change {s : Γ(E.obj,⊤)} (n : s ≠ 0) : ∃ z : Γ(M.obj,⊤), z ≠ 0 := by
  let _ : Y.Over (Spec (.of R)) := ⟨π⟩
  have : IsProper (Y ↘ Spec (.of R)) := ‹IsProper π›
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of R))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of R))
  have t : IsPullback q (X ↘ Spec (.of S)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := a
  let B := globalSectionsBaseChangeLinearEquiv t M.obj
    (bijective_cohomologyBaseChange_zero t M.obj)
  let w := j.inv.app ⊤ s
  have hw : w ≠ 0 := fun h => n ((ConcreteCategory.bijective_of_isIso
    (j.inv.app ⊤)).injective (h.trans (map_zero (j.inv.app ⊤).hom).symm))
  by_contra! h
  have k (z : S ⊗[R] Γ(M.obj,⊤)) : B z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul r u => rw [h u,TensorProduct.tmul_zero,map_zero]
    | add x y hx hy => rw [map_add,hx,hy,add_zero]
  exact hw ((B.apply_symm_apply w).symm.trans (k (B.symm w)))

end
end EPI.Incidence.Coble.TwoWeights.Applications
