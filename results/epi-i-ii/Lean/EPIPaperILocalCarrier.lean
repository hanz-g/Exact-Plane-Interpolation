import EPIPaperILocalTensor
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! A finite carrier for all parameter values. Only the two columns and the input coefficients need lie in finite spans. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}

namespace Binary
open Polynomial
variable (r : PowerSeries K) (a : ℕ) (T : Submodule K (Binary K))

variable {a} {U V : Submodule K (Binary K)} {A B : Binary K}

theorem tensor_mem (g : A ∈ V) (h : B ∈ V) {w : Fin (a+1) → PowerSeries K}
    (l : ∀ i, C (w i) ∈ U) : tensor A B a w ∈ U*V^a := by
  induction a with
  | zero =>
    rw [tensor,pow_zero,mul_one]
    exact l _
  | succ n ih =>
    rw [tensor]
    apply Submodule.add_mem
    · rw [mul_comm,pow_succ,← mul_assoc]
      exact Submodule.mul_mem_mul (ih fun i => l i.castSucc) g
    exact Submodule.mul_mem_mul (l _) (V.pow_mem_pow h _)

variable {R : Type*} [CommRing R] [Algebra K R]
    (ρ : R →ₐ[K] PowerSeries K)

def collect (i : Fin (a+1)) : (Fin (a+1) → R) →ₗ[K] Binary K :=
  ((Polynomial.CAlgHom (R:=K) (A:=PowerSeries K)).comp ρ).toLinearMap.comp
    (LinearMap.proj i)

def values (E : Submodule K (Fin (a+1) → R)) : Submodule K (Binary K) :=
  ⨆ i : Fin (a+1), E.map (collect ρ i)

theorem values_mem {E : Submodule K (Fin (a+1) → R)} {w : Fin (a+1) → R} (h : w ∈ E)
    (i : Fin (a+1)) : C (ρ (w i)) ∈ values ρ E := by
  have b : E.map (collect ρ i) ≤ values ρ E := le_iSup (fun j => E.map (collect ρ j)) i
  exact b ⟨w,h,rfl⟩

theorem values_fg (E : Submodule K (Fin (a+1) → R)) [FiniteDimensional K E] :
    (values ρ E).FG := by
  have b : E.FG := Module.Finite.iff_fg.mp inferInstance
  exact Submodule.fg_iSup _ (fun i => b.map _)

theorem carrier (E : Submodule K (Fin (a+1) → R)) [FiniteDimensional K E]
    (b : V.FG) : ∃ M : Submodule K (Binary K), FiniteDimensional K M ∧
      ∀ A ∈ V, ∀ B ∈ V, ∀ w ∈ E, tensor A B a (ρ ∘ w) ∈ M :=
  ⟨values ρ E * V^a,Module.Finite.iff_fg.mpr ((values_fg ρ E).mul (b.pow _)),
    fun _ g _ h _ w => tensor_mem g h (values_mem ρ w)⟩

end Binary

end
end EPI.MovingZero
