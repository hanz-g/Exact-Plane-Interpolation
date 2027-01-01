import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-! The actual closed pullback kernel for a native finite locally free
coefficient sheaf, with unique lift into the literal ideal tensor. -/
namespace EPI.NativeClosedBundleSectionKernel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry
universe u

theorem actual_native_closed_bundle_section_kernel
    {X : Scheme.{u}} (D : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X)
    (s : Γ(E.obj,⊤)) :
    D.subschemeι.pullbackSectionsLE E.obj ⊤ ⊤ D.subschemeι.preimage_top.ge s = 0 ↔
      ∃! y : Γ(E.obj ⊗ D.sheaf,⊤),
        (E.obj ◁ D.sheafι ≫ (ρ_ E.obj).hom).app ⊤ y = s := by
  let B : E.obj ⊗ D.sheaf ⟶ E.obj ⊗ (𝟙_ X.Modules) := E.obj ◁ D.sheafι
  let Q : E.obj ⊗ (𝟙_ X.Modules) ⟶ E.obj ⊗ D.pushforwardSubscheme :=
    E.obj ◁ D.toPushforwardSubscheme
  let v : Γ(E.obj ⊗ (𝟙_ X.Modules),⊤) := (ρ_ E.obj).inv.app ⊤ s
  have hRow := D.shortExact_tensor_toPushforwardSubscheme E.obj
  have hExact : Function.Exact ⇑(B.app ⊤) ⇑(Q.app ⊤) :=
    TauCeti.AlgebraicGeometry.Scheme.Modules.exact_sections hRow
  let : Mono B := hRow.mono_f
  have hB : Function.Injective (B.app ⊤) :=
    TauCeti.AlgebraicGeometry.Scheme.Modules.sections_injective B
  let T : E.obj ⊗ D.pushforwardSubscheme ⟶
      (pushforward D.subschemeι).obj ((Scheme.Modules.pullback D.subschemeι).obj E.obj) :=
    D.tensorPushforwardSubschemeHom E.obj
  let : IsIso T := D.isIso_tensorPushforwardSubschemeHom E
  have hT : Function.Injective (T.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (T.app ⊤)).injective
  have hUnit : T.app ⊤ (Q.app ⊤ v) =
      ((pullbackPushforwardAdjunction D.subschemeι).unit.app E.obj).app ⊤ s := by
    have h := congrArg (fun a : E.obj ⟶
        (pushforward D.subschemeι).obj ((Scheme.Modules.pullback D.subschemeι).obj E.obj) =>
      a.app ⊤ s) (D.tensorPushforwardSubschemeHom_unit E.obj)
    simpa only [T,Q,v,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] using h
  have hPB : D.subschemeι.pullbackSectionsLE E.obj ⊤ ⊤ D.subschemeι.preimage_top.ge s =
      T.app ⊤ (Q.app ⊤ v) := by
    rw [D.subschemeι.pullbackSectionsLE_top,Scheme.Hom.pullbackSections_apply]
    exact hUnit.symm
  have hZero : D.subschemeι.pullbackSectionsLE E.obj ⊤ ⊤ D.subschemeι.preimage_top.ge s = 0 ↔
      Q.app ⊤ v = 0 := by
    have hTzero : T.app ⊤ (0 : Γ(E.obj ⊗ D.pushforwardSubscheme,⊤)) = 0 :=
      map_zero (ConcreteCategory.hom (T.app ⊤))
    rw [hPB]
    constructor
    · intro h
      exact hT (h.trans hTzero.symm)
    · intro h
      exact (congrArg (fun z : Γ(E.obj ⊗ D.pushforwardSubscheme,⊤) => T.app ⊤ z) h).trans hTzero
  have hRv : (ρ_ E.obj).hom.app ⊤ v = s := by
    have h := congrArg (fun a : E.obj ⟶ E.obj => a.app ⊤ s) (ρ_ E.obj).inv_hom_id
    simpa only [v,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app,ConcreteCategory.id_apply] using h
  have hR : Function.Injective ((ρ_ E.obj).hom.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso ((ρ_ E.obj).hom.app ⊤)).injective
  have hLift (y : Γ(E.obj ⊗ D.sheaf,⊤)) :
      (E.obj ◁ D.sheafι ≫ (ρ_ E.obj).hom).app ⊤ y = s ↔ B.app ⊤ y = v := by
    rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply]
    change (ρ_ E.obj).hom.app ⊤ (B.app ⊤ y) = s ↔ B.app ⊤ y = v
    exact ⟨fun h => hR (h.trans hRv.symm),fun h => (congrArg
      ((ρ_ E.obj).hom.app ⊤) h).trans hRv⟩
  rw [hZero]
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := (hExact v).mp hz
    refine ⟨y,(hLift y).mpr hy,?_⟩
    intro z hz
    exact hB (((hLift z).mp hz).trans hy.symm)
  · rintro ⟨y,hy,_⟩
    exact (hExact v).mpr ⟨y,(hLift y).mp hy⟩

end
end EPI.NativeClosedBundleSectionKernel
