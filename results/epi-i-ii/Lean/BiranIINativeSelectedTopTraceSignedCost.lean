import BiranIINativeTopJetTraceDefects

/-! Compatibility names for the literal selected trace kernel and its signed cost.
Both mathematical statements are provided by the checked top-trace defect theorem. -/
namespace BiranII.NativeSelectedTopTraceSignedCost
open BiranII BiranII.NativeTopJetTraceMotion LinearMap Module
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] {I : Type v}

def topTraceLowerKernelEquiv (n : I → ℕ) (p : I → k × k) (d : ℕ) :
    LinearMap.ker (topJetTrace n p d) ≃ₗ[k] LinearMap.ker (atSites n p d) :=
  BiranII.NativeTopJetTraceDefects.actual_topJetTrace_kernel_lower_equiv n p d

theorem actual_topJetTrace_signed_cost [Fintype I] (n : I → ℕ) (p : I → k × k) (d : ℕ) :
    (codim (range (topJetTrace n p d)) : ℤ) =
      (jetLength n : ℤ) - tri d +
        finrank k (ker (atSites n p d)) -
        finrank k (Targets k n ⧸ range (atSites n p (d+1))) :=
  BiranII.NativeTopJetTraceDefects.actual_topJetTrace_signed_defect n p d

end
end BiranII.NativeSelectedTopTraceSignedCost
