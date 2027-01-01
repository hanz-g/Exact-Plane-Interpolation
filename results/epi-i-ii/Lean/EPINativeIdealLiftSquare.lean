import EPINativeClosedBundleSectionKernel
import EPINativeDoubleIdealInclusion
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! A single square-ideal test for derivative injectivity and the marked pole lift. -/
namespace EPI.NativeProjectedClosedJet
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u



theorem idealApp_injective {X : Scheme.{u}} (D : X.IdealSheafData)
    (E : FiniteLocallyFreeSheaf X) :
    Function.Injective ((E.obj ◁ D.sheafι ≫ (ρ_ E.obj).hom).app ⊤) := by
  let B : E.obj ⊗ D.sheaf ⟶ E.obj ⊗ (𝟙_ X.Modules) := E.obj ◁ D.sheafι
  let : Mono B := (D.shortExact_tensor_toPushforwardSubscheme E.obj).mono_f
  have hB : Function.Injective (B.app ⊤) :=
    TauCeti.AlgebraicGeometry.Scheme.Modules.sections_injective B
  have hR : Function.Injective ((ρ_ E.obj).hom.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso ((ρ_ E.obj).hom.app ⊤)).injective
  intro x y h
  rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at h
  exact hB (hR h)

/-- If a lift to the ideal tensor vanishes on the same closed subscheme,
its image vanishes on the square, using the actual two inclusions. -/
theorem idealLift_square {X : Scheme.{u}} (J H : X.IdealSheafData) (hPow : J*J = H)
    (hJ : J.IsEffectiveCartier) (E : X.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree X E)
    (x : Γ(E,⊤)) (v : Γ(E ⊗ J.sheaf,⊤))
    (hv : (E ◁ J.sheafι ≫ (ρ_ E).hom).app ⊤ v = x)
    (hz : J.subschemeι.pullbackSectionsLE (E ⊗ J.sheaf) ⊤ ⊤ J.subschemeι.preimage_top.ge v = 0) :
    H.subschemeι.pullbackSectionsLE E ⊤ ⊤ H.subschemeι.preimage_top.ge x = 0 := by
  let V : FiniteLocallyFreeSheaf X := ⟨E,hV⟩
  let I₀ := (InvertibleSheaf.toFiniteLocallyFree X).obj hJ.toInvertibleSheaf
  let W : X.Modules := E ⊗ J.sheaf
  let W₀ : FiniteLocallyFreeSheaf X :=
    ⟨W,(Scheme.Modules.isFiniteLocallyFree X).prop_tensor hV I₀.property⟩
  let i : W ⟶ E := E ◁ J.sheafι ≫ (ρ_ E).hom
  let μ : W ⊗ J.sheaf ⟶ E ⊗ H.sheaf :=
    (α_ E J.sheaf J.sheaf).hom ≫
      E ◁ (J.sheafMul J ≫ eqToHom (congrArg sheaf hPow))
  let iH : E ⊗ H.sheaf ⟶ E := E ◁ H.sheafι ≫ (ρ_ E).hom
  let t : W ⊗ J.sheaf ⟶ W := W ◁ J.sheafι ≫ (ρ_ W).hom
  have hFact : t ≫ i = μ ≫ iH := actual_native_double_ideal_inclusion E J H hPow
  have hHI : Function.Injective ((Scheme.Modules.Hom.app (X := X) iH ⊤)) :=
    idealApp_injective H V
  obtain ⟨u,hu,_⟩ :=
    (EPI.NativeClosedBundleSectionKernel.actual_native_closed_bundle_section_kernel J W₀ v).mp hz
  have h := congrArg (fun m : W ⊗ J.sheaf ⟶ E =>
    Scheme.Modules.Hom.app (X := X) m ⊤ u) hFact
  have he : (Scheme.Modules.Hom.app (X := X) i ⊤) ((Scheme.Modules.Hom.app (X := X) t ⊤) u) = (Scheme.Modules.Hom.app (X := X) iH ⊤) ((Scheme.Modules.Hom.app (X := X) μ ⊤) u) := by
    have hLComp := ConcreteCategory.congr_hom
      (Scheme.Modules.Hom.comp_app (X := X) (U := ⊤) (φ := t) (ψ := i)) u
    have hRComp := ConcreteCategory.congr_hom
      (Scheme.Modules.Hom.comp_app (X := X) (U := ⊤) (φ := μ) (ψ := iH)) u
    exact hLComp.symm.trans (h.trans hRComp)
  have hu' : (Scheme.Modules.Hom.app (X := X) iH ⊤) ((Scheme.Modules.Hom.app (X := X) μ ⊤) u) = x :=
    he.symm.trans ((congrArg ((Scheme.Modules.Hom.app (X := X) i ⊤)) hu).trans hv)
  exact (EPI.NativeClosedBundleSectionKernel.actual_native_closed_bundle_section_kernel H V x).mpr
    ⟨(Scheme.Modules.Hom.app (X := X) μ ⊤) u,hu',fun w hw => hHI (hw.trans hu'.symm)⟩

end
end EPI.NativeProjectedClosedJet
