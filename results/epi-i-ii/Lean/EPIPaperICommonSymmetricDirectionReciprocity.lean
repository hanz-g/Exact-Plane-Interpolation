import EPIPaperICommonSymmetricDirectionMatrix
import Mathlib.Tactic.LinearCombination

/-! The off-diagonal ideals in the two changes of basis agree, even over a nonlocal ring -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Polynomial
variable {A : Type u} [CommRing A] {J : Ideal A} {u₀ : ℕ → ℕ}
variable {k m d : ℕ} {p : A[X]}


variable {V : ModuleCat.{u} A}

theorem pair_split (b : Module.Basis Bool A V) (x : V) :
    x = b.repr x false • b false + b.repr x true • b true := by
  have t := b.sum_repr x
  rwa [Fintype.sum_bool,add_comm,eq_comm] at t

theorem reverse_entry (b c : Module.Basis Bool A V)
    (h : c.repr (b false) true ∈ J) : b.repr (c false) true ∈ J := by
  have co (i : Bool) :
      (if i = false then (1:A) else 0) =
        c.repr (b false) false * b.repr (c false) i +
        c.repr (b false) true * b.repr (c true) i := by
    have v := congrArg (fun x => b.repr x i) (pair_split c (b false))
    simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
      Module.Basis.repr_self,Finsupp.single_apply] at v
    simpa only [eq_comm] using v
  have e := co false
  have t := co true
  simp only [↓reduceIte,Bool.true_eq_false] at e t
  have w : b.repr (c false) true =
      c.repr (b false) true * (b.repr (c true) false * b.repr (c false) true -
      b.repr (c true) true * b.repr (c false) false) := by
    linear_combination (b.repr (c false) true)*e - (b.repr (c false) false)*t
  exact w.symm ▸ Ideal.mul_mem_right _ J h

theorem direction_iff (a : Monotone u₀) (s : ∀ i, u₀ (i+1) ≤ u₀ i + d)
    (b c : Module.Basis Bool A V) (h : c.repr (b false) true ∈ J ^ d)
    {v w : Fin (m+1) → A} (r : write b m v = write c m w) :
    v ∈ flag J u₀ m ↔ w ∈ flag J u₀ m :=
  ⟨direction_le a s b c h r,direction_le a s c b (reverse_entry b c h) r.symm⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
