import EPINativeSectionNaturality
import EPIActualOpenModuleCompatibleBasis
import EPIActualNativeLaurentChartReadback

/-! The existing direct restriction of a native frame reads back to
restriction of the same ambient section, not a new basis. -/
noncomputable section
namespace EPI.ActualNativeLaurentChartReadback
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}}

private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

theorem native_direct_subopen_frame_ambient_section
    (M : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (e : O V.toScheme ≅ M.restrict V.ι) :
    ambientCompatibleFrameSection M U (nativeDirectSubopenFrame h M e) =
      M.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection M V e) := by
  let f : U.toScheme ⟶ V.toScheme := X.homOfLE h
  let T : V.toScheme.Opens := f ''ᵁ (⊤ : U.toScheme.Opens)
  let W₀ : X.Opens := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let W₁ : X.Opens := (f ≫ V.ι) ''ᵁ (⊤ : U.toScheme.Opens)
  let W₂ : X.Opens := V.ι ''ᵁ T
  have hh : f ≫ V.ι = U.ι := X.homOfLE_ι h
  have h₁ : W₀ = W₁ := by
    apply TopologicalSpace.Opens.ext
    change U.ι '' ((⊤ : U.toScheme.Opens) : Set U.toScheme) =
      (f ≫ V.ι) '' ((⊤ : U.toScheme.Opens) : Set U.toScheme)
    exact congrArg (fun g : U.toScheme ⟶ X =>
      g '' ((⊤ : U.toScheme.Opens) : Set U.toScheme)) hh.symm
  have h₂ : W₁ = W₂ := by simp [W₁,W₂,T]
  let j₀ : U ⟶ W₀ := eqToHom U.ι_image_top.symm
  let j₁ : W₀ ⟶ W₁ := eqToHom h₁
  let j₂ : W₁ ⟶ W₂ := eqToHom h₂
  let j₃ : W₂ ⟶ V := homOfLE (V.ι_image_le T)
  let s := ambientCompatibleFrameSection M V e
  let x : Γ(M,W₂) := (M.restrictAppIso V.ι T).hom
    (e.hom.app T ((f.appIso ⊤).inv (1 : Γ(U.toScheme,⊤))))
  have hRead : ambientCompatibleFrameSection M U (nativeDirectSubopenFrame h M e) =
      M.presheaf.map j₀.op (M.presheaf.map j₁.op (M.presheaf.map j₂.op x)) := by
    rfl
  have hOne : (f.appIso (⊤ : U.toScheme.Opens)).inv (1 : Γ(U.toScheme,⊤)) =
      (1 : Γ(V.toScheme,T)) := map_one (f.appIso (⊤ : U.toScheme.Opens)).inv.hom
  have hx : x = M.presheaf.map j₃.op s := by
    change (M.restrictAppIso V.ι T).hom
      (e.hom.app T ((f.appIso ⊤).inv (1 : Γ(U.toScheme,⊤)))) = _
    rw [hOne]
    have he := frameHom_app M V s T (1 : Γ(V.toScheme,T))
    rw [ambientCompatibleFrameSection_hom] at he
    simpa only [map_one,one_smul] using he
  have hj : ((j₀ ≫ j₁) ≫ j₂) ≫ j₃ = homOfLE h := Subsingleton.elim _ _
  calc
    _ = M.presheaf.map j₀.op (M.presheaf.map j₁.op (M.presheaf.map j₂.op
      (M.presheaf.map j₃.op s))) := hRead.trans
        (congrArg (fun y : Γ(M,W₂) => M.presheaf.map j₀.op (M.presheaf.map j₁.op
          (M.presheaf.map j₂.op y))) hx)
    _ = _ := by
      rw [EPI.NativeSectionNaturality.restrict_comp M j₀ j₁, EPI.NativeSectionNaturality.restrict_comp M (j₀ ≫ j₁) j₂,
        EPI.NativeSectionNaturality.restrict_comp M ((j₀ ≫ j₁) ≫ j₂) j₃, hj]

end EPI.ActualNativeLaurentChartReadback
