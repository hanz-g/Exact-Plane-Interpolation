import EPIActualNativeModuleCommonImage
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! A native line multiplication whose local ranges equal the actual
sections of a fixed ideal factors as the same ideal sheaf inclusion.
No separately built image ideal object is needed. -/
noncomputable section
namespace EPI.NativeSameIdealFromCofinalImage
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualModulePointwiseLift
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem native_same_ideal_iso_of_cofinal_range {X : Scheme.{u}} {M : X.Modules}
    (I : X.IdealSheafData)
    (m : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (h : ∀ (U : X.Opens) (x : U), ∃ (V : X.Opens) (_ : V ⟶ U),
      x.val ∈ V ∧ Function.Injective (m.app V) ∧
        Set.range (m.app V) = (I.sections V : Set Γ(X,V))) :
    ∃ e : M ≅ I.sheaf, e.hom ≫ I.sheafι = m := by
  have hm : ∀ U : X.Opens, Function.Injective (m.app U) :=
    native_app_injective_of_locally_injective m fun U x => by
      obtain ⟨V,j,hx,hi,_⟩ := h U x
      exact ⟨V,j,hx,hi⟩
  refine native_iso_of_mutual_local_image m I.sheafι hm I.sheafι_app_injective ?_ ?_
  · intro U s x
    obtain ⟨V,j,hx,_,hr⟩ := h U x
    let t := M.presheaf.map j.op s
    have ht : m.app V t ∈ (I.sections V : Set Γ(X,V)) :=
      (congrArg (fun B : Set Γ(X,V) => m.app V t ∈ B) hr).mp ⟨t,rfl⟩
    have hn := ConcreteCategory.congr_hom (m.mapPresheaf.naturality j.op) s
    exact ⟨V,j,hx,I.sectionMk (m.app V t) ht,(I.sheafι_app_sectionMk _ ht).trans hn⟩
  · intro U s x
    obtain ⟨V,j,hx,_,hr⟩ := h U x
    let t := I.sheaf.presheaf.map j.op s
    have hmem : I.sheafι.app V t ∈ I.sections V := I.sheafι_app_mem V t
    have ht : I.sheafι.app V t ∈ Set.range (m.app V) :=
      (congrArg (fun B : Set Γ(X,V) => I.sheafι.app V t ∈ B) hr).mpr hmem
    obtain ⟨s',hs'⟩ := ht
    exact ⟨V,j,hx,s',hs'.trans (I.sheafι_app_map j s)⟩

end EPI.NativeSameIdealFromCofinalImage
