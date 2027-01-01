import TauCeti.AlgebraicGeometry.Scheme.Opens
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.Algebra.Category.Ring.Epi

/-! Exact affine-section restriction maps of the actual closed inclusions.
The same affine open in the ambient scheme is used for both subschemes. -/
namespace BiranII.ClosedSubschemeActualAffineRestrictionMap
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_closed_inclusion_appLE_is_quotient_factor
    {X : Scheme.{u}} (I J : X.IdealSheafData) (hIJ : I ≤ J) (U : X.affineOpens) :
    let r := Scheme.IdealSheafData.inclusion hIJ
    let UI := I.subschemeι ⁻¹ᵁ U.val
    let UJ := J.subschemeι ⁻¹ᵁ U.val
    ∃ hp : UJ ≤ r ⁻¹ᵁ UI,
      (I.subschemeObjIso U).inv ≫ r.appLE UI UJ hp ≫ (J.subschemeObjIso U).hom =
        CommRingCat.ofHom (Ideal.Quotient.factor (hIJ U)) := by
  intro r UI UJ
  let i : I.subscheme ⟶ X := I.subschemeι
  let j : J.subscheme ⟶ X := J.subschemeι
  have hr : r ≫ i = j := Scheme.IdealSheafData.inclusion_subschemeι hIJ
  have hp : UJ ≤ r ⁻¹ᵁ UI := by
    change j ⁻¹ᵁ U.val ≤ r ⁻¹ᵁ i ⁻¹ᵁ U.val
    exact le_of_eq ((congrArg (fun f : J.subscheme ⟶ X => f ⁻¹ᵁ U.val) hr).symm)
  refine ⟨hp,?_⟩
  let rr := r.appLE UI UJ hp
  let eI := I.subschemeObjIso U
  let eJ := J.subschemeObjIso U
  let mI : Γ(X,U.val) ⟶ CommRingCat.of (Γ(X,U.val) ⧸ I.ideal U) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))
  let mJ : Γ(X,U.val) ⟶ CommRingCat.of (Γ(X,U.val) ⧸ J.ideal U) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (J.ideal U))
  let q : CommRingCat.of (Γ(X,U.val) ⧸ I.ideal U) ⟶
      CommRingCat.of (Γ(X,U.val) ⧸ J.ideal U) :=
    CommRingCat.ofHom (Ideal.Quotient.factor (hIJ U))
  have hI : i.app U.val = mI ≫ eI.inv := I.subschemeι_app U
  have hJ : j.app U.val = mJ ≫ eJ.inv := J.subschemeι_app U
  have hComp : i.app U.val ≫ rr = j.app U.val :=
    (Scheme.Hom.comp_appLE r i U.val UJ hp).symm.trans
      ((Scheme.Hom.congr_appLE _ hr U.val UJ hp le_rfl).trans (Scheme.Hom.appLE_eq_app j))
  have hQ : mI ≫ q = mJ := by
    change CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)) ≫
        CommRingCat.ofHom (Ideal.Quotient.factor (hIJ U)) =
      CommRingCat.ofHom (Ideal.Quotient.mk (J.ideal U))
    rw [← CommRingCat.ofHom_comp, Ideal.Quotient.factor_comp_mk]
  let _ : Epi mI := ConcreteCategory.epi_of_surjective mI Ideal.Quotient.mk_surjective
  change eI.inv ≫ rr ≫ eJ.hom = q
  apply (cancel_epi mI).mp
  calc
    mI ≫ eI.inv ≫ rr ≫ eJ.hom = i.app U.val ≫ rr ≫ eJ.hom := by
      rw [hI, Category.assoc]
    _ = j.app U.val ≫ eJ.hom := by rw [← Category.assoc, hComp]
    _ = mJ := by rw [hJ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = mI ≫ q := hQ.symm

end
end BiranII.ClosedSubschemeActualAffineRestrictionMap
