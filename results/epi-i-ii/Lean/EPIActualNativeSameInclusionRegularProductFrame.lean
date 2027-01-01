import EPIActualNativeSingleProductCommonCoefficient

/-! Exact chosen-frame readback for an isomorphism over the same
native ambient inclusion. It supplies the missing local compatibility
for the signed original product before pullback to W. -/
noncomputable section
namespace EPI.ActualNativeRegularProductPullback
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeFramedScalarData EPI.ActualNativeFramedRange
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {L M : X.Modules}

private abbrev O (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

private theorem regular_at_open_top (U : X.Opens) {a : Γ(X,U)} (ha : IsRegular a) :
    IsRegular (U.topIso.inv a) := by
  apply (Commute.isRegular_iff (fun r => mul_comm (U.topIso.inv a) r)).mpr
  intro r t h
  apply (ConcreteCategory.bijective_of_isIso U.topIso.hom).1
  apply ha.left
  exact (by simpa only [map_mul,U.topIso.inv_hom_id_apply] using congrArg U.topIso.hom h)

theorem actual_native_same_inclusion_sends_regular_product_frame
    (I : X.IdealSheafData) (g : L ⟶ M) (e : product I M ≅ L)
    (he : e.hom ≫ g = productι I M)
    (U : X.affineOpens) (a : Γ(X,U.val)) (ha : IsRegular a)
    (hI : I.ideal U = Ideal.span (Set.singleton a))
    (b : NativeFramedCoefficient g U.val a) :
    ∃ eI : O U.val.toScheme ≅ (product I M).restrict U.val.ι,
      eI.hom ≫ (restrictFunctor U.val.ι).map (productι I M) =
        (O U.val.toScheme).globalSectionsSmul (U.val.topIso.inv a) ≫ b.targetFrame.hom ∧
      eI.hom ≫ (restrictFunctor U.val.ι).map e.hom = b.sourceFrame.hom := by
  obtain ⟨eI,hE⟩ := actual_regular_product_has_native_coefficient I M U a ha hI b.targetFrame
  refine ⟨eI,hE,?_⟩
  let T := U.val.toScheme
  let R := restrictFunctor U.val.ι
  let L₀ := L.restrict U.val.ι
  let M₀ := M.restrict U.val.ι
  let g₀ : L₀ ⟶ M₀ := R.map g
  let e₀ : O T ⟶ L₀ := eI.hom ≫ R.map e.hom
  have hg : R.map e.hom ≫ g₀ = R.map (productι I M) :=
    (R.map_comp e.hom g).symm.trans (congrArg R.map he)
  have hcom : e₀ ≫ g₀ = b.sourceFrame.hom ≫ g₀ :=
    (Category.assoc _ _ _).trans ((congrArg (fun k => eI.hom ≫ k) hg).trans
      (hE.trans b.coefficient.symm))
  have hi : Function.Injective (g₀.app ⊤) :=
    native_framed_app_injective g₀ b.sourceFrame b.targetFrame (U.val.topIso.inv a)
      b.coefficient (regular_at_open_top U.val ha)
  apply L₀.unitHomEquivTop.injective
  apply hi
  exact congrArg (fun k : O T ⟶ M₀ => M₀.unitHomEquivTop k) hcom

end EPI.ActualNativeRegularProductPullback
