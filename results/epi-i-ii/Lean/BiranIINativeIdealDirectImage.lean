import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import EPIPaperICriticalNativeUnitPullbackStructural
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import BiranIISchemeModuleAffineCover

/-! If the actual structural direct-image unit is an isomorphism, then
the actual module direct image of an ideal sheaf is exactly its schematic
ideal pushforward. The isomorphism commutes with the canonical inclusion
in the actual direct image of the structure sheaf. -/
namespace BiranII.NativeIdealDirectImage
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open EPIPaperI.CriticalNativeUnitPullbackStructural
open BiranII.SchemeModuleAffineCover
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
def nativeStructureDirectImage {X Y : Scheme.{u}} (p : X ⟶ Y) :
    nativeUnit Y ⟶ (pushforward p).obj (nativeUnit X) :=
  (pullbackPushforwardAdjunction p).unit.app (nativeUnit Y) ≫
    (pushforward p).map (nativePullbackUnitIso p).hom

theorem actual_native_structure_direct_image_app
    {X Y : Scheme.{u}} (p : X ⟶ Y) (U : Y.Opens) (s : Γ(Y,U)) :
    (nativeStructureDirectImage p).app U s = p.app U s :=
  nativeUnit_pullback_app_structural p U s


theorem actual_native_ideal_direct_image_over_structure
    {X Y : Scheme.{u}} (p : X ⟶ Y) [QuasiCompact p]
    (I : X.IdealSheafData) (hp : IsIso (nativeStructureDirectImage p)) :
    ∃ e : (pushforward p).obj I.sheaf ≅ (I.map p).sheaf,
      e.hom ≫ (I.map p).sheafι ≫ nativeStructureDirectImage p =
        (pushforward p).map I.sheafι := by
  let η := nativeStructureDirectImage p
  let _ : IsIso η := hp
  let J := I.map p
  let N := (pushforward p).obj I.sheaf
  let incI : I.sheaf ⟶ nativeUnit X := I.sheafι
  let incJ : J.sheaf ⟶ nativeUnit Y := J.sheafι
  let P : N ⟶ (pushforward p).obj (nativeUnit X) := (pushforward p).map incI
  let φ : N ⟶ nativeUnit Y := P ≫ inv η
  have hφ : φ ≫ η = P := by simp [φ]
  have hφapp (U : Y.Opens) (s : Γ(N,U)) :
      η.app U (φ.app U s) = incI.app (p ⁻¹ᵁ U) s := by
    have h := ConcreteCategory.congr_hom (congrArg
      (fun (f : N ⟶ (pushforward p).obj (nativeUnit X)) => f.app U) hφ) s
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    change η.app U (φ.app U s) = incI.app (p ⁻¹ᵁ U) s at h
    exact h
  have hKer (U : Y.affineOpens) (t : Γ(Y,U.val)) :
      t ∈ J.ideal U ↔ I.subschemeι.app (p ⁻¹ᵁ U.val) (p.app U.val t) = 0 := by
    change t ∈ (I.subschemeι ≫ p).ker.ideal U ↔ _
    rw [Scheme.Hom.ker_apply]
    exact RingHom.mem_ker
  have hAff (U : Y.affineOpens) (s : Γ(N,U.val)) : φ.app U.val s ∈ J.ideal U := by
    let t : Γ(Y,U.val) := φ.app U.val s
    change t ∈ J.ideal U
    apply (hKer U t).mpr
    have hs : η.app U.val (φ.app U.val s) = p.app U.val t :=
      actual_native_structure_direct_image_app p U.val t
    rw [← hs,hφapp U.val s]
    exact I.subschemeι_app_sheafι_app (p ⁻¹ᵁ U.val) s
  have hm (U : Y.Opens) (s : Γ(N,U)) : φ.app U s ∈ J.sections U := by
    apply mem_sections_of_forall_affineOpens
    intro V i
    have h : φ.app V.val (N.presheaf.map i.op s) =
        Y.presheaf.map i.op (φ.app U s) :=
      ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) s
    rw [← h]
    exact hAff V _
  let ψ : N ⟶ J.sheaf := J.sheafLift φ hm
  have hψ₀ : ψ ≫ incJ = φ := J.sheafLift_ι φ hm
  have hψ : ψ ≫ incJ ≫ η = P := (Category.assoc _ _ _).symm.trans
    ((congrArg (fun u : N ⟶ nativeUnit Y => u ≫ η) hψ₀).trans hφ)
  have hψapp (U : Y.Opens) (s : Γ(N,U)) :
      η.app U (incJ.app U (ψ.app U s)) = incI.app (p ⁻¹ᵁ U) s := by
    have h := ConcreteCategory.congr_hom (congrArg
      (fun (f : N ⟶ nativeUnit Y) => f.app U) hψ₀) s
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    exact (congrArg (η.app U) h).trans (hφapp U s)
  have hIso : IsIso ψ := by
    apply isIso_of_affine_refinements ψ (fun _ : Unit => (⊤ : Y.Opens))
    · simp
    · intro _ U _
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      constructor
      · intro s t hs
        apply I.sheafι_app_injective (p ⁻¹ᵁ U.val)
        change incI.app _ s = incI.app _ t
        rw [← hψapp U.val s, ← hψapp U.val t, hs]
      · intro t
        let c : Γ(Y,U.val) := incJ.app U.val t
        let z : Γ(X,p ⁻¹ᵁ U.val) := η.app U.val c
        have hc : c ∈ J.sections U.val := J.sheafι_app_mem U.val t
        have hc' : c ∈ J.ideal U := (J.sections_eq_ideal U) ▸ hc
        have ht := (hKer U c).mp hc'
        have hz : z ∈ I.sections (p ⁻¹ᵁ U.val) := by
          apply I.mem_sections_iff.mpr
          have hs : z = p.app U.val c := actual_native_structure_direct_image_app p U.val c
          rw [hs]
          exact ht
        let s : Γ(N,U.val) := I.sectionMk z hz
        refine ⟨s,J.sheafι_app_injective U.val ?_⟩
        change incJ.app U.val (ψ.app U.val s) = incJ.app U.val t
        apply (ConcreteCategory.bijective_of_isIso (η.app U.val)).1
        rw [hψapp U.val s]
        exact I.sheafι_app_sectionMk z hz
  let _ : IsIso ψ := hIso
  exact ⟨asIso ψ,hψ⟩

end
end BiranII.NativeIdealDirectImage
