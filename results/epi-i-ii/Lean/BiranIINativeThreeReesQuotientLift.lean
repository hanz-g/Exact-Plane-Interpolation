import BiranIINativeThreeReesLocalQuotientLift
import BiranIINativeThreeReesKernelPrimitive
import BiranIINativeThreeReesStructureSections
import BiranIINativeKernelDifferenceCocycle
import BiranIINativeThreeOrderedPairGluing

/-! Actual global quotient lift: already checked local lifts on
the literal three chart cover, exact native cochain primitive,
and actual corrected section gluing. No new assumptions. -/
namespace BiranII.NativeThreeReesStructureAcyclic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open BiranII.NativeThreeReesLaurentFraction BiranII.NativeThreeReesLaurentSections
open BiranII.NativeThreeReesThreeOpenPrimitive
open BiranII.NativeKernelDifferenceCocycle BiranII.NativeThreeOrderedPairGluing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

theorem actual_native_three_rees_global_quotient_lift
    (M N : (Xr k).Modules) (f : O k ⟶ M) (g : M ⟶ N) (hfg : f ≫ g = 0)
    (hC : (ShortComplex.mk f g hfg).ShortExact) : Function.Surjective (g.app ⊤) := by
  let C := ShortComplex.mk f g hfg
  let _ : Mono C.f := hC.mono_f
  let U : Fin 3 → (Xr k).Opens := S k
  have hCov : (⨆ i, U i) = ⊤ :=
    BiranII.NativeThreeReesStructureSections.native_three_rees_cover k
  intro s
  let j (i : Fin 3) : U i ⟶ (⊤ : (Xr k).Opens) := homOfLE le_top
  have hT (i : Fin 3) : ∃ t : Γ(M,U i), g.app (U i) t = N.presheaf.map (j i).op s :=
    actual_native_three_rees_local_quotient_lift k M N f g hfg hC i _
  choose t ht using hT
  obtain ⟨c,hc,hCoc⟩ := actual_native_kernel_difference_cocycle C hC.exact U ⊤ j s t ht
  obtain ⟨d,h01,h02,h12⟩ := native_kernel_primitive k c hCoc
  have h₀₁ : nativePairCorrection f (U 0) (U 1) (t 0) (t 1) (d 0) (d 1) :=
    (hc 0 1).symm.trans (congrArg (f.app (U 0 ⊓ U 1)) h01).symm
  have h₀₂ : nativePairCorrection f (U 0) (U 2) (t 0) (t 2) (d 0) (d 2) :=
    (hc 0 2).symm.trans (congrArg (f.app (U 0 ⊓ U 2)) h02).symm
  have h₁₂ : nativePairCorrection f (U 1) (U 2) (t 1) (t 2) (d 1) (d 2) :=
    (hc 1 2).symm.trans (congrArg (f.app (U 1 ⊓ U 2)) h12).symm
  exact actual_native_three_ordered_pair_gluing f g hfg U ⊤ j hCov.ge s t ht d h₀₁ h₀₂ h₁₂


end
end BiranII.NativeThreeReesStructureAcyclic
