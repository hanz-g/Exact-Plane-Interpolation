import BiranIINativeTwoOpenSectionLift
import BiranIINativePushforwardEpiBasis
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! The genuinely named scheme module category: local injectivity,
exactness in the middle, and surjectivity on an actual open basis
give a native short exact row. This uses the actual categorical
kernel and the sheaf locality of equality, not an abstracted stalk model. -/
namespace BiranII.NativeBasisShortExact
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open BiranII.NativePushforwardEpiBasis
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

private theorem eq_of_basis {X : Scheme.{u}} {A B : X.Modules} (f g : A ⟶ B)
    {ι : Type v} (V : ι → X.Opens) (hV : Opens.IsBasis (Set.range V))
    (hEq : ∀ i, f.app (V i) = g.app (V i)) : f = g := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  apply TopCat.Presheaf.IsSheaf.section_ext B.isSheaf
  intro x hx
  obtain ⟨W,⟨i,rfl⟩,hxW,hWU⟩ := Opens.isBasis_iff_nbhd.mp hV hx
  let j : V i ⟶ U := homOfLE hWU
  have hf := ConcreteCategory.congr_hom (f.mapPresheaf.naturality j.op) s
  have hg := ConcreteCategory.congr_hom (g.mapPresheaf.naturality j.op) s
  refine ⟨V i,hWU,hxW,?_⟩
  exact hf.symm.trans ((ConcreteCategory.congr_hom (hEq i) (A.presheaf.map j.op s)).trans hg)

private theorem native_mono_of_basis {X : Scheme.{u}} {A B : X.Modules} (f : A ⟶ B)
    {ι : Type v} (V : ι → X.Opens) (hV : Opens.IsBasis (Set.range V))
    (hf : ∀ i, Function.Injective (f.app (V i))) : Mono f := by
  constructor
  intro M a b e
  apply eq_of_basis a b V hV
  intro i
  apply ConcreteCategory.hom_ext
  intro s
  apply hf i
  have h := congrArg (fun t : M ⟶ B => t.app (V i) s) e
  exact h

private theorem mono_app_injective {X : Scheme.{u}} {A B : X.Modules} (f : A ⟶ B)
    [Mono f] (U : X.Opens) : Function.Injective (f.app U) := by
  let T : X.Modules ⥤ _ := SheafOfModules.evaluation X.ringCatSheaf (op U)
  let _ : PreservesFiniteLimits T :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op U)))
  exact (ModuleCat.mono_iff_injective (T.map f)).mp inferInstance

theorem actual_native_basis_comp_zero {X : Scheme.{u}} {A B C : X.Modules}
    (f : A ⟶ B) (g : B ⟶ C)
    {ι : Type v} (V : ι → X.Opens) (hV : Opens.IsBasis (Set.range V))
    (hE : ∀ i, Function.Exact (f.app (V i)) (g.app (V i))) : f ≫ g = 0 := by
  apply eq_of_basis (f ≫ g) 0 V hV
  intro i
  apply ConcreteCategory.hom_ext
  intro s
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.zero_app]
  exact (hE i _).mpr ⟨s,rfl⟩

theorem actual_native_basis_shortExact {X : Scheme.{u}} (S : ShortComplex X.Modules)
    {ι : Type v} (V : ι → X.Opens) (hV : Opens.IsBasis (Set.range V))
    (hI : ∀ i, Function.Injective (S.f.app (V i)))
    (hE : ∀ i, Function.Exact (S.f.app (V i)) (S.g.app (V i)))
    (hS : ∀ i, Function.Surjective (S.g.app (V i))) : S.ShortExact := by
  let f := S.f
  let g := S.g
  let k := kernel.ι g
  let l := kernel.lift g f S.zero
  have hl : l ≫ k = f := kernel.lift_ι _ _ _
  have hk : k ≫ g = 0 := kernel.condition g
  have hlS (i : ι) : Function.Surjective (l.app (V i)) := by
    intro y
    have hy : g.app (V i) (k.app (V i) y) = 0 := by
      have h := congrArg (fun t : kernel g ⟶ S.X₃ => t.app (V i) y) hk
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.zero_app] at h
      exact h
    obtain ⟨x,hx⟩ := (hE i _).mp hy
    have hx' : k.app (V i) (l.app (V i) x) = f.app (V i) x :=
      congrArg (fun t : S.X₁ ⟶ S.X₂ => t.app (V i) x) hl
    exact ⟨x,mono_app_injective k (V i) (hx'.trans hx)⟩
  have hL : Epi l := native_epi_of_basis_section_lifts l V hV hlS
  have hEx : S.Exact := S.exact_iff_epi_kernel_lift.mpr hL
  exact ShortComplex.ShortExact.mk' hEx (native_mono_of_basis f V hV hI)
    (native_epi_of_basis_section_lifts g V hV hS)

end
end BiranII.NativeBasisShortExact
