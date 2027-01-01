import BiranIINativePushforwardGlobalSectionsCokernel
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-! Actual left exactness of ordinary native sections. The kernel map
is the real section map of the given native short exact row; no derived
cohomology or chosen vector-space model enters. -/
namespace BiranII.NativeGroundSectionsKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ground_sections_kernel
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (S : ShortComplex X.Modules) (hS : S.ShortExact) :
    ∃ e : Γ(S.X₁,⊤) ≃ₗ[k] LinearMap.ker (nativeActualGroundSectionsMap k S.g),
      ∀ s : Γ(S.X₁,⊤), (e s).val = nativeActualGroundSectionsMap k S.f s := by
  let F := SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))
  let _ : F.Additive := ⟨by
    intro A B f g
    apply ConcreteCategory.hom_ext _ _
    intro z
    rfl⟩
  let hZero : F.PreservesZeroMorphisms := ⟨by
    intro A B
    apply ConcreteCategory.hom_ext _ _
    intro z
    rfl⟩
  let _ : F.PreservesZeroMorphisms := hZero
  let S' := @ShortComplex.map _ _ _ _ _ _ S F hZero
  have hF : PreservesFiniteLimits F := inferInstance
  obtain ⟨he,hm⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp hF S hS
  have hEx : Function.Exact (S.f.app ⊤) (S.g.app ⊤) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S').mp he
  have hInj : Function.Injective (S.f.app ⊤) :=
    (ModuleCat.mono_iff_injective (F.map S.f)).mp hm
  let f := nativeActualGroundSectionsMap k S.f
  let g := nativeActualGroundSectionsMap k S.g
  let q : Γ(S.X₁,⊤) →ₗ[k] LinearMap.ker g :=
    f.codRestrict (LinearMap.ker g) (fun s => LinearMap.mem_ker.mpr
      ((hEx (S.f.app ⊤ s)).mpr ⟨s,rfl⟩))
  have hq : Function.Bijective q := by
    constructor
    · intro s t h
      exact hInj (congrArg Subtype.val h)
    · intro z
      have hz : g z.val = 0 := LinearMap.mem_ker.mp z.property
      have hz' : S.g.app ⊤ z.val = 0 := hz
      obtain ⟨s,hs⟩ := (hEx z.val).mp hz'
      exact ⟨s,Subtype.ext hs⟩
  exact ⟨LinearEquiv.ofBijective q hq,fun _ => rfl⟩

end
end BiranII.NativeGroundSectionsKernel
