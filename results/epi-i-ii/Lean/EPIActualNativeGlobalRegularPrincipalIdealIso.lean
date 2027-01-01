import EPIActualNativeModuleCommonImage
import EPIActualPrincipalScalarGluing
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! A globally specified regular principal equation gives an actual
native ideal-module frame with the same original scalar inclusion.
This glues the genuine local equal images and does not assume that
the scheme is affine. -/
noncomputable section
namespace EPI.ActualNativeGlobalRegularPrincipalIdealIso
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open Scheme.IdealSheafData EPI.ActualModulePointwiseLift EPI.ActualPrincipalSpecialization
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem exists_actual_native_regular_global_principal_ideal_iso
    {X : Scheme.{u}} (I : X.IdealSheafData) (s : Γ(X,⊤))
    (hReg : ∀ V : X.Opens, IsRegular (X.presheaf.map V.leTop.op s))
    (hI : ∀ U : X.affineOpens,
      I.ideal U = Ideal.span (Set.singleton (X.presheaf.map U.val.leTop.op s))) :
    ∃ e : O X ≅ I.sheaf, e.hom ≫ I.sheafι = (O X).globalSectionsSmul s := by
  let f := (O X).globalSectionsSmul s
  let g := I.sheafι
  have he (U : X.Opens) (q : Γ(X,U)) :
      f.app U q = X.presheaf.map U.leTop.op s * q :=
    native_scalar_app_eq_smul (O X) s U q
  have hf (U : X.Opens) : Function.Injective (f.app U) := by
    intro a b h
    exact (hReg U).left ((he U a).symm.trans (h.trans (he U b)))
  have hg (U : X.Opens) : Function.Injective (g.app U) := I.sheafι_app_injective U
  refine native_iso_of_mutual_local_image f g hf hg ?_ ?_
  · intro U q x
    obtain ⟨V,hVa,hxV,hVU⟩ := exists_isAffineOpen_mem_and_subset x.property
    let A : X.affineOpens := ⟨V,hVa⟩
    let j : V ⟶ U := homOfLE hVU
    let r : Γ(X,V) := (O X).presheaf.map j.op q
    let a := X.presheaf.map V.leTop.op s
    let b : Γ(X,V) := f.app V r
    have hMul : b = r*a := (he V r).trans (mul_comm a r)
    have hI' : I.ideal A = (Ideal.span (Set.singleton a) : Ideal Γ(X,V)) := hI A
    have hb : b ∈ I.ideal A :=
      (congrArg (fun L : Ideal Γ(X,V) => b ∈ L) hI').mpr
        (Ideal.mem_span_singleton'.mpr ⟨r,hMul.symm⟩)
    have hb' : b ∈ I.sections V := (I.sections_eq_ideal A).symm ▸ hb
    refine ⟨V,j,hxV,I.sectionMk b hb',?_⟩
    exact (I.sheafι_app_sectionMk b hb').trans (ConcreteCategory.congr_hom (f.mapPresheaf.naturality j.op) q)
  · intro U q x
    obtain ⟨V,hVa,hxV,hVU⟩ := exists_isAffineOpen_mem_and_subset x.property
    let A : X.affineOpens := ⟨V,hVa⟩
    let j : V ⟶ U := homOfLE hVU
    let b := I.sheaf.presheaf.map j.op q
    let a := X.presheaf.map V.leTop.op s
    let y : Γ(X,V) := g.app V b
    have hy : y ∈ I.ideal A := (I.sections_eq_ideal A) ▸ I.sheafι_app_mem V b
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp ((hI A) ▸ hy)
    refine ⟨V,j,hxV,r,?_⟩
    exact (he V r).trans ((mul_comm a r).trans (hr.trans
      (ConcreteCategory.congr_hom (g.mapPresheaf.naturality j.op) q)))

end EPI.ActualNativeGlobalRegularPrincipalIdealIso
