import EPIActualNativeAffineIdealTilde

/-! The actual affine ideal-associated-sheaf isomorphism carries each
literal included ideal section to the associated-sheaf section of the
same ideal element. This is the map-level trace needed for actual
conormal Euler frames, not just the object-level iso. -/
noncomputable section
namespace EPI.ActualNativeAffineIdealTildeSectionTrace
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open EPI.ActualNativeAffineIdealTilde
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : CommRingCat.{u}} (I : (Spec R).IdealSheafData) (J : Ideal R)
variable (hTop : J.map (algebraMap R Γ(Spec R,⊤)) = I.sections ⊤)
private abbrev e := actualNativeAffineIdealIsoTilde I J hTop
private abbrev eJ := actualSpecIdealTopSectionEquiv I J hTop

theorem actual_native_affine_ideal_tilde_inv_top (x : J) :
    (e I J hTop).inv.val.app (.op ⊤) (tilde.toOpen (ModuleCat.of R J) ⊤ x) =
      eJ I J hTop x := by
  let P : ModuleCat R := ModuleCat.of R Γ(I.sheaf, (⊤ : (Spec R).Opens))
  let a : ModuleCat.of R J ⟶ P := (eJ I J hTop).toModuleIso.hom
  have hInv : (e I J hTop).inv =
      (tilde.functor R).map a≫I.sheaf.fromTildeΓ := rfl
  have h₁ := ConcreteCategory.congr_hom (tilde.toOpen_map_app a
    (⊤ : TopologicalSpace.Opens (PrimeSpectrum R))) x
  have h₂ := ConcreteCategory.congr_hom (Scheme.Modules.toOpen_fromTildeΓ_app
    I.sheaf (⊤ : (Spec R).Opens)) (a x)
  change (tilde.map a).val.app (.op ⊤) (tilde.toOpen (ModuleCat.of R J) ⊤ x) =
    tilde.toOpen P ⊤ (a x) at h₁
  change I.sheaf.fromTildeΓ.val.app (.op ⊤) (tilde.toOpen P ⊤ (a x)) =
    I.sheaf.presheaf.map (⊤ : (Spec R).Opens).leTop.op (a x) at h₂
  have h₀ : I.sheaf.presheaf.map (⊤ : (Spec R).Opens).leTop.op (a x)=a x := by
    have hSub : (⊤ : (Spec R).Opens).leTop.op = 𝟙 (op (⊤ : (Spec R).Opens)) :=
      Subsingleton.elim _ _
    have hMap : I.sheaf.presheaf.map (⊤ : (Spec R).Opens).leTop.op =
        𝟙 (I.sheaf.presheaf.obj (op (⊤ : (Spec R).Opens))) :=
      (congrArg I.sheaf.presheaf.map hSub).trans (I.sheaf.presheaf.map_id _)
    exact (ConcreteCategory.congr_hom hMap (a x)).trans (CategoryTheory.id_apply _)
  rw [hInv]
  change I.sheaf.fromTildeΓ.val.app (.op ⊤)
    ((tilde.map a).val.app (.op ⊤) (tilde.toOpen (ModuleCat.of R J) ⊤ x))=_
  exact (congrArg (I.sheaf.fromTildeΓ.val.app (.op ⊤)) h₁).trans (h₂.trans h₀)

theorem actual_native_affine_ideal_tilde_hom_top (x : J) :
    (e I J hTop).hom.val.app (.op ⊤) (eJ I J hTop x) =
      tilde.toOpen (ModuleCat.of R J) ⊤ x := by
  let h := actual_native_affine_ideal_tilde_inv_top I J hTop x
  have hId := ConcreteCategory.congr_hom
    (congrArg (fun f => f.val.app (.op ⊤)) ((e I J hTop).inv_hom_id))
    (tilde.toOpen (ModuleCat.of R J) ⊤ x)
  change (e I J hTop).hom.val.app (.op ⊤)
    ((e I J hTop).inv.val.app (.op ⊤) (tilde.toOpen (ModuleCat.of R J) ⊤ x)) = _ at hId
  exact (congrArg ((e I J hTop).hom.val.app (.op ⊤)) h).symm.trans hId

end EPI.ActualNativeAffineIdealTildeSectionTrace
