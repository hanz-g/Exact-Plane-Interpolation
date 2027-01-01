import EPIPaperISexticOriginalDVRGlobalKernel
import Mathlib.LinearAlgebra.Quotient.Basic

/-! From the actual geometric kernel fork to the lattice reduction
map used in §13.3. The target is the global sections of the specified
central-fibre pushforward module; restriction to W is separate. -/
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u

namespace EPIPaperISexticProj
variable (R : Type u) [CommRing R]
variable {X : Scheme.{u}} [X.Over (Spec (.of R))]
variable {M N : X.Modules}

/-- The actual top-open restriction on the same given module sheaves,
as an R-linear map with the original base action. -/
def originalCobleTopMap (f : M ⟶ N) : Γ(M, ⊤) →ₗ[R] Γ(N, ⊤) :=
  (globalSectionsLinearEquivSectionsBaseTop R N).symm.toLinearMap.comp
    ((((sectionsBasePresheafFunctor R).map f).app (op (⊤ : X.Opens))).hom.comp
      (globalSectionsLinearEquivSectionsBaseTop R M).toLinearMap)

theorem originalCobleTopMap_apply (f : M ⟶ N) (s : Γ(M, ⊤)) :
    originalCobleTopMap R f s = f.app ⊤ s := rfl

variable (L : X.Modules) (τ : R)

/-- The exact submodule τ·H⁰(L), not just the kernel of a
convenient equation chosen at the level of ordinary functions. -/
def originalCobleLatticeParameterRange : Submodule R Γ(L, ⊤) :=
  (originalCobleTopMap R (originalCobleParameterOnSheaf R L τ)).range

theorem originalCobleLatticeParameterRange_mem (s : Γ(L, ⊤)) :
    s ∈ originalCobleLatticeParameterRange R L τ ↔ ∃ t : Γ(L, ⊤), τ • t = s := by
  change (∃ t : Γ(L, ⊤), originalCobleTopMap R (originalCobleParameterOnSheaf R L τ) t = s) ↔ _
  simp only [originalCobleTopMap_apply, originalCobleParameterOnSheaf_top]

variable (ρ : L ⟶ N) (hτ : originalCobleParameterOnSheaf R L τ ≫ ρ = 0)
variable (hk : IsLimit (KernelFork.ofι (originalCobleParameterOnSheaf R L τ) hτ))

include hτ hk

theorem originalCobleLatticeParameterRange_eq_ker :
    originalCobleLatticeParameterRange R L τ = (originalCobleTopMap R ρ).ker := by
  ext s
  rw [originalCobleLatticeParameterRange_mem, LinearMap.mem_ker, originalCobleTopMap_apply]
  exact (originalCobleSpecialization_global_kernel R L τ ρ hτ hk s).symm

/-- On the same line-bundle sections, reduction modulo the originating
base parameter is an injection into the actual central module sections. -/
def originalCobleLatticeReduction :
    (Γ(L, ⊤) ⧸ originalCobleLatticeParameterRange R L τ) →ₗ[R] Γ(N, ⊤) :=
  (originalCobleTopMap R ρ).range.subtype.comp
    ((originalCobleTopMap R ρ).quotKerEquivRange.toLinearMap.comp
      (Submodule.quotEquivOfEq _ _ (originalCobleLatticeParameterRange_eq_ker R L τ ρ hτ hk)).toLinearMap)

theorem originalCobleLatticeReduction_injective :
    Function.Injective (originalCobleLatticeReduction R L τ ρ hτ hk) :=
  Subtype.val_injective.comp ((originalCobleTopMap R ρ).quotKerEquivRange.injective.comp
    (Submodule.quotEquivOfEq _ _ (originalCobleLatticeParameterRange_eq_ker R L τ ρ hτ hk)).injective)

theorem originalCobleLatticeReduction_read (s : Γ(L, ⊤)) :
    originalCobleLatticeReduction R L τ ρ hτ hk (Submodule.Quotient.mk s) = ρ.app ⊤ s := by
  change ((originalCobleTopMap R ρ).quotKerEquivRange
    ((Submodule.quotEquivOfEq _ _ (originalCobleLatticeParameterRange_eq_ker R L τ ρ hτ hk))
      (Submodule.Quotient.mk s))).1 = ρ.app ⊤ s
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]
  exact originalCobleTopMap_apply R ρ s

end EPIPaperISexticProj
