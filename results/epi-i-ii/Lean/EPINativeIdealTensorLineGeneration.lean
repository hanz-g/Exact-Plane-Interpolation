import EPIChangeOfCartierTwist
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-! Actual ideal-tensor line inclusion and native generation at every
point outside that same Cartier ideal support. -/
namespace EPI.NativeIdealTensorLineGeneration
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

/-- The actual inclusion of an ideal-twisted line preserves generation
at a point outside the given Cartier ideal support. -/
theorem actual_native_ideal_tensor_line_generation_outside_support
    {X : Scheme.{u}} (A : InvertibleSheaf X)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (s : Γ((A.tensorProduct hI.toInvertibleSheaf).obj,⊤))
    (x : X) (hx : x ∉ I.support)
    (hs : x ∈ (A.tensorProduct hI.toInvertibleSheaf).obj.nonvanishingLocus s) :
    let e := InvertibleSheaf.tensorProductObjIso A hI.toInvertibleSheaf
    let a : A.obj ⊗ I.sheaf ⟶ A.obj := A.obj ◁ I.sheafι ≫ (ρ_ A.obj).hom
    x ∈ A.obj.nonvanishingLocus (a.app ⊤ (e.hom.app ⊤ s)) := by
  let B := A.tensorProduct hI.toInvertibleSheaf
  let g := X.fromSpecResidueField x
  let Y := Spec (X.residueField x)
  let F := Scheme.Modules.pullback g
  let N : Y.Modules := F.obj A.obj
  let e : B.obj ≅ A.obj ⊗ I.sheaf := InvertibleSheaf.tensorProductObjIso A hI.toInvertibleSheaf
  let a : A.obj ⊗ I.sheaf ⟶ A.obj := A.obj ◁ I.sheafι ≫ (ρ_ A.obj).hom
  have hTop : I.comap g = ⊤ := by
    apply (support_eq_bot_iff _).mp
    rw [support_comap]
    apply bot_unique
    intro y hy
    change g y ∈ I.support at hy
    exact (hx ((X.fromSpecResidueField_apply x y) ▸ hy)).elim
  let K : Y.IdealSheafData := ⊤
  obtain ⟨u,hu⟩ := EPI.Incidence.Coble.Hartogs.twist_iso g
    (H := I) (C := K) (N := N) (M := A.obj)
    (Iso.refl N) hTop hI (isEffectiveCartier_top Y)
  let : IsIso (EPI.Incidence.Coble.Hartogs.includeIdeal N K) := by
    change IsIso (N ◁ K.sheafι ≫ (ρ_ N).hom)
    let : IsIso K.sheafι := inferInstanceAs (IsIso (⊤ : Y.IdealSheafData).sheafι)
    let : IsIso (N ◁ K.sheafι) := by
      let eTop : K.sheaf ≅ (𝟙_ Y.Modules) := asIso K.sheafι
      let G : Y.Modules ⥤ Y.Modules := tensorLeft N
      let eN : N ⊗ K.sheaf ≅ N ⊗ (𝟙_ Y.Modules) := G.mapIso eTop
      exact eN.isIso_hom
    infer_instance
  let : IsIso (u.hom ≫ F.map a) := by
    change IsIso (u.hom ≫ (Scheme.Modules.pullback g).map
      (EPI.Incidence.Coble.Hartogs.includeIdeal A.obj I))
    rw [hu]
    infer_instance
  let : IsIso (F.map a) := IsIso.of_isIso_comp_left u.hom (F.map a)
  let : IsIso (F.map (e.hom ≫ a)) := by
    rw [F.map_comp]
    infer_instance
  let h : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ (⊤ : X.Opens) :=
    g.preimage_top.ge
  have hs' : g.pullbackSectionsLE B.obj ⊤ ⊤ h s ≠ 0 :=
    (Scheme.Modules.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero
      (M := B.obj) (x := x) s (Opens.mem_top x)).mp hs
  have hnat := g.pullbackSectionsLE_naturality B.obj ⊤ ⊤ h (e.hom ≫ a) s
  have hRead : (e.hom ≫ a).app ⊤ s = a.app ⊤ (e.hom.app ⊤ s) := by
    exact ConcreteCategory.congr_hom
      (Scheme.Modules.Hom.comp_app (X := X) (U := ⊤) (φ := e.hom) (ψ := a)) s
  change x ∈ A.obj.nonvanishingLocus (a.app ⊤ (e.hom.app ⊤ s))
  apply (Scheme.Modules.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero
    (M := A.obj) (x := x) (a.app ⊤ (e.hom.app ⊤ s)) (Opens.mem_top x)).mpr
  intro hz
  have heq : (F.map (e.hom ≫ a)).app ⊤ (g.pullbackSectionsLE B.obj ⊤ ⊤ h s) = 0 :=
    hnat.trans ((congrArg (g.pullbackSectionsLE A.obj ⊤ ⊤ h) hRead).trans hz)
  exact hs' ((ConcreteCategory.bijective_of_isIso ((F.map (e.hom ≫ a)).app ⊤)).injective
    (heq.trans (map_zero (ConcreteCategory.hom ((F.map (e.hom ≫ a)).app ⊤))).symm))


end
end EPI.NativeIdealTensorLineGeneration
