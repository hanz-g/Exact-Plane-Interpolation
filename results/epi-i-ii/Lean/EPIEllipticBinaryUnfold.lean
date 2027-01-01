import EPIEllipticBinaryTraceAtRoot

/-! The trace orbit unfolds to the two-sided character sum. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

theorem unfold_sum [CharZero K] (P : P₀ˣ) (a : Decay f) (e : ∀ d, f (-d) = f d) :
    HasSum (fun d : ℤ => f d * (P^d).val) (constantCoeff (fibre (traceAt P) f)) := by
  have u := (a.weigh (fun d => (P^d).val)).summable.hasSum
  have b := ((Equiv.neg ℤ).hasSum_iff).mpr u
  have c := double_sum (X+C (traceAt P)) a
  rw [WithPiTopology.hasSum_iff_hasSum_coeff] at c
  specialize c 0
  simp only [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_C,trace_centre,trace_root] at c
  have e1 := c.unique ((u.add b).congr_fun (fun d => by
    rw [Function.comp_apply,Equiv.neg_apply,e,mul_add]))
  rw [fibre,map_mul,e1,mul_add,← add_mul,← map_add,half_add,map_one,one_mul]
  exact u

end
end EPI.Elliptic.Binary
