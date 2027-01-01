import EPIPaperICommonSymmetricDirectionHomogeneous
import EPIPaperICommonSymmetricSaturatedSpecialize

/-! Full two by two substitution. The single off-diagonal test suffices without a unit or field assumption -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Polynomial
variable {A : Type u} [CommRing A] {J : Ideal A} {u₀ : ℕ → ℕ}
variable {k m d : ℕ} {p : A[X]}


variable {V : ModuleCat.{u} A}

theorem pair_expression (b : Module.Basis Bool A V) (x : V) :
    substPair b 1 (X : A[X]) (SymmetricAlgebra.ι A V x) =
    C (b.repr x false) + X * C (b.repr x true) := by
  have t : x = b.repr x false • b false + b.repr x true • b true := by
    have t := b.sum_repr x
    rwa [Fintype.sum_bool,add_comm,eq_comm] at t
  conv_lhs => rw [t]
  rw [map_add,map_smul,map_smul,Algebra.smul_def,Algebra.smul_def,
    map_add,map_mul,map_mul,AlgHom.commutes,AlgHom.commutes,substPair_basis,substPair_basis]
  change C _ * 1 + C _ * X = _
  rw [mul_one,mul_comm (C _) X]

theorem direction_le (a : Monotone u₀) (s : ∀ i, u₀ (i+1) ≤ u₀ i + d)
    (b c : Module.Basis Bool A V) (h : c.repr (b false) true ∈ J ^ d)
    {v w : Fin (m+1) → A} (r : write b m v = write c m w) (t : v ∈ flag J u₀ m) :
    w ∈ flag J u₀ m := by
  apply flag_of_costs
  change costs J u₀ 0 (form (algebraMap A A[X]) 1 X w)
  rw [← substPair_value,← r,write_val]
  have g := costs.binary a s (c.repr (b false) false) h
    (c.repr (b true) false) (c.repr (b true) true) t
  simp only [form,map_sum,map_mul,map_pow,AlgHom.commutes,pair_expression]
  exact g

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
