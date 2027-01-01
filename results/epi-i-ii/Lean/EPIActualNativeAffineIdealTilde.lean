import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Localization.Algebra
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! Native ideal sheaf of an affine ideal, proved directly by localization of
its actual sections (no broad quasi-coherent/normal-cone dependency).
The given top equality retains the ideal from the actual closed immersion. -/
noncomputable section
namespace EPI.ActualNativeAffineIdealTilde
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : CommRingCat.{u}} (I : (Spec R).IdealSheafData)
  (J : Ideal R)

private theorem actual_spec_algebraMap_top :
    algebraMap R Γ(Spec R, ⊤) = (Scheme.ΓSpecIso R).inv.hom := by
  rw [IsAffineOpen.algebraMap_Spec_obj]
  rw [show homOfLE (le_top : (⊤ : (Spec R).Opens) ≤ ⊤) = 𝟙 _ from Subsingleton.elim _ _]
  rw [op_id]
  have h : (Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.map (𝟙 (op (⊤ : (Spec R).Opens))) = (Scheme.ΓSpecIso R).inv :=
    (congrArg (fun k : Γ(Spec R,⊤) ⟶ Γ(Spec R,⊤) =>
      (Scheme.ΓSpecIso R).inv≫k) ((Spec R).presheaf.map_id _)).trans (Category.comp_id _)
  exact congrArg CommRingCat.Hom.hom h

private theorem actual_spec_algebraMap_res (U : (Spec R).Opens) :
    ((Spec R).presheaf.map U.leTop.op).hom.comp (algebraMap R Γ(Spec R, ⊤)) =
      algebraMap R Γ(Spec R, U) := by
  rw [actual_spec_algebraMap_top, IsAffineOpen.algebraMap_Spec_obj]; rfl

/-- Native sections of an ideal, using its exact included functions. -/
def actualSpecIdealSectionEquiv (U : (Spec R).Opens)
    (L : Ideal Γ(Spec R, U)) (hL : L = I.sections U) :
    L ≃ₗ[R] Γ(I.sheaf, U) :=
  ((LinearEquiv.ofEq L (I.sections U) hL).restrictScalars R).trans
    ((I.sheafSectionsEquiv U).symm.restrictScalars R)

theorem actualSpecIdealSectionEquiv_include (U : (Spec R).Opens)
    (L : Ideal Γ(Spec R, U)) (hL : L = I.sections U) (x : L) :
    Scheme.Modules.Hom.app I.sheafι U (actualSpecIdealSectionEquiv I U L hL x) = x.val := by
  rw [← I.coe_sheafSectionsEquiv_apply]
  simp only [actualSpecIdealSectionEquiv, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.coe_ofEq_apply]; rfl

private theorem actual_top_idealMap_bijective :
    Function.Bijective (Algebra.idealMap Γ(Spec R, ⊤) J) := by
  have hbij : Function.Bijective (algebraMap R Γ(Spec R, ⊤)) := by
    rw [actual_spec_algebraMap_top]
    exact ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv
  constructor
  · intro a b e
    apply Subtype.ext
    exact hbij.1 (congrArg Subtype.val e)
  · intro a
    obtain ⟨b, hb, he⟩ := (Ideal.mem_map_iff_of_surjective _ hbij.2).mp a.property
    exact ⟨⟨b, hb⟩, Subtype.ext he⟩

/-- Actual top sections correspond to the same coefficient ideal J. -/
def actualSpecIdealTopSectionEquiv
    (hTop : J.map (algebraMap R Γ(Spec R, ⊤)) = I.sections ⊤) :
    J ≃ₗ[R] Γ(I.sheaf, ⊤) :=
  (LinearEquiv.ofBijective _ (actual_top_idealMap_bijective J)).trans
    (actualSpecIdealSectionEquiv I ⊤ _ hTop)

theorem actualSpecIdealTopSectionEquiv_include
    (hTop : J.map (algebraMap R Γ(Spec R, ⊤)) = I.sections ⊤) (x : J) :
    Scheme.Modules.Hom.app I.sheafι ⊤ (actualSpecIdealTopSectionEquiv I J hTop x) =
      (Scheme.ΓSpecIso R).inv x.val := by
  rw [actualSpecIdealTopSectionEquiv, LinearEquiv.trans_apply,
    actualSpecIdealSectionEquiv_include]
  change algebraMap R Γ(Spec R, ⊤) x.val = _
  rw [actual_spec_algebraMap_top]

private theorem actual_ideal_basic_map (f : R)
    (hTop : J.map (algebraMap R Γ(Spec R, ⊤)) = I.sections ⊤) :
    J.map (algebraMap R Γ(Spec R, (show (Spec R).Opens from PrimeSpectrum.basicOpen f))) =
      I.sections (show (Spec R).Opens from PrimeSpectrum.basicOpen f) := by
  let U : (Spec R).affineOpens := ⟨(show (Spec R).Opens from PrimeSpectrum.basicOpen f), IsAffineOpen.Spec_basicOpen f⟩
  let V : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have h : U ≤ V := show U.val ≤ V.val from le_top
  have he : (I.ideal V).map ((Spec R).presheaf.map (homOfLE h).op).hom =
      I.ideal U := I.map_ideal h
  rw [← I.sections_eq_ideal V, ← I.sections_eq_ideal U, ← hTop,
    Ideal.map_map] at he
  change J.map (((Spec R).presheaf.map U.val.leTop.op).hom.comp
    (algebraMap R Γ(Spec R, ⊤)))=I.sections U.val at he
  change J.map (algebraMap R Γ(Spec R,U.val))=I.sections U.val
  exact (congrArg (fun φ : R →+* Γ(Spec R,U.val) => J.map φ)
    (actual_spec_algebraMap_res U.val)).symm.trans he

/-- Native affine ideal sections localize along the same actual restriction.
This is the precise Mathlib localizing criterion for the native ideal sheaf. -/
theorem actual_native_ideal_isLocalizing
    (hTop : J.map (algebraMap R Γ(Spec R, ⊤)) = I.sections ⊤) :
    IsLocalizing (modulesSpecToSheaf.obj I.sheaf) := by
  intro f
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen f
  let B := Γ(Spec R, U)
  let e₀ := actualSpecIdealTopSectionEquiv I J hTop
  let e₁ := actualSpecIdealSectionEquiv I U (J.map (algebraMap R B))
    (actual_ideal_basic_map I J f hTop)
  let r := ((modulesSpecToSheaf.obj I.sheaf).obj.map U.leTop.op).hom
  have h : r.comp e₀.toLinearMap = e₁.toLinearMap.comp (Algebra.idealMap B J) := by
    ext x
    apply I.sheafι_app_injective U
    change Scheme.Modules.Hom.app I.sheafι U
      (I.sheaf.presheaf.map U.leTop.op (e₀ x)) =
        Scheme.Modules.Hom.app I.sheafι U (e₁ (Algebra.idealMap B J x))
    rw [I.sheafι_app_map, actualSpecIdealTopSectionEquiv_include,
      actualSpecIdealSectionEquiv_include]
    rfl
  apply (IsLocalizedModule.comp_iff_of_bijective_right (.powers f)
      e₀.toLinearMap e₀.bijective).mp
  change IsLocalizedModule (.powers f) (r.comp e₀.toLinearMap)
  rw [h]
  have hLoc : IsLocalizedModule (.powers f) (Algebra.idealMap B J) := inferInstance
  exact (IsLocalizedModule.comp_iff_of_bijective_left (.powers f)
    e₁.toLinearMap e₁.bijective).mpr hLoc

/-- The native ideal sheaf is its actual coefficient module's associated sheaf.
The chosen isomorphism is the counit inverse with the explicit top-section map. -/
def actualNativeAffineIdealIsoTilde
    (hTop : J.map (algebraMap R Γ(Spec R, ⊤)) = I.sections ⊤) :
    I.sheaf ≅ tilde (ModuleCat.of R J) := by
  letI h : IsIso I.sheaf.fromTildeΓ :=
    (isIso_fromTildeΓ_iff_isLocalizing I.sheaf).2
      (actual_native_ideal_isLocalizing I J hTop)
  exact (asIso I.sheaf.fromTildeΓ).symm ≪≫
    (tilde.functor R).mapIso (actualSpecIdealTopSectionEquiv I J hTop).toModuleIso.symm

end EPI.ActualNativeAffineIdealTilde
