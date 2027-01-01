import EPIActualNativeRegularIdealProductSameInsertion
import EPISchemeActualIdealTimesModuleTensorSheafificationIso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic

/-! The named native site tensor of two actual regularly principal
ideal modules equals the product ideal module over its canonical
common multiplication/inclusion. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealProductSameInsertion
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.SchemeActualIdealTimesModule EPI.ActualIdealRegularFrame EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

private theorem actual_ideal_subordinate_scalar_basis {X : Scheme.{u}} (J : X.IdealSheafData)
    (hJ : RegularPrincipalAroundEveryPoint J) :
    ∀ (U : X.Opens) (x : X), x ∈ U →
      ∃ (V : X.Opens), V ≤ U ∧ x ∈ V ∧
        ∃ s : Γ(J.sheaf,V), Function.Bijective (fun r : Γ(X,V) => r • s) := by
  intro U x hx
  obtain ⟨A,hA,b,hb,hJA⟩ := hJ x
  let V := U ⊓ A.val
  let s := J.sheaf.presheaf.map (homOfLE (inf_le_right : V ≤ A.val)).op (generatorSection J A b hJA)
  exact ⟨V,inf_le_left,⟨hx,hA⟩,s,
    scalar_mul_generator_bijective_on_subopen J A b hJA hb.left V inf_le_right⟩

theorem exists_actual_native_regular_ideal_site_tensor_product_iso
    {X : Scheme.{u}} (I J : X.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (hJ : RegularPrincipalAroundEveryPoint J) :
    ∃ e : TauCeti.SheafOfModules.tensorProduct X.sheaf I.sheaf J.sheaf ≅ (I*J).sheaf,
      e.hom ≫ (I*J).sheafι =
        (TauCeti.SheafOfModules.tensorProductIso X.sheaf I.sheaf J.sheaf).hom ≫
          tensorSheafificationComparison I J.sheaf ≫ inclusion I J.sheaf ≫ J.sheafι := by
  obtain ⟨e,he⟩ := exists_actual_native_regular_ideal_times_ideal_same_insertion I J hI hJ
  let f := tensorSheafificationComparison I J.sheaf
  let _ : IsIso f := isIso_tensorSheafificationComparison I J.sheaf (actual_ideal_subordinate_scalar_basis J hJ)
  let E := TauCeti.SheafOfModules.tensorProductIso X.sheaf I.sheaf J.sheaf
  refine ⟨E ≪≫ asIso f ≪≫ e,?_⟩
  let p : (show X.Modules from (idealTimesModule I J.sheaf).toSheafOfModules) ⟶ J.sheaf :=
    inclusion I J.sheaf
  let q := (I*J).sheafι
  have hp : e.hom ≫ q = p ≫ J.sheafι := he
  change (E.hom ≫ f ≫ e.hom) ≫ q = E.hom ≫ f ≫ p ≫ J.sheafι
  exact (Category.assoc E.hom (f ≫ e.hom) q).trans
    ((congrArg (fun h => E.hom ≫ h) (Category.assoc f e.hom q)).trans
      (congrArg (fun h => E.hom ≫ f ≫ h) hp))

end EPI.ActualNativeRegularIdealProductSameInsertion
