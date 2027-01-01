import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-! Algebra of a single seam in Paper II. The geometric application uses two restriction maps.
Their matching space is defined without a surface or a semicontinuity hypothesis. -/
namespace BiranII
open Module LinearMap
noncomputable section

variable {K V W S : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup S] [Module K S]

/-- The equalizer in Prop. 2.2, represented by the difference of the traces. -/
def seam (r : V →ₗ[K] S) (s : W →ₗ[K] S) : Submodule K (V × W) :=
  ker (r.coprod (-s))

theorem mem_seam (r : V →ₗ[K] S) (s : W →ₗ[K] S) (v : V) (w : W) :
    (v,w) ∈ seam r s ↔ r v = s w := by
  simp [seam, ← sub_eq_add_neg, sub_eq_zero]

/-- Pairwise position, not a claim that the allowed geometric coordinate
    changes can put the images in this position. -/
def transverse (U L : Submodule K S) : Prop :=
  finrank K (U ⊓ L : Submodule K S) = finrank K U + finrank K L - finrank K S

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- The trace kernels contribute independently, as does the common trace. -/
theorem seam_dim (r : V →ₗ[K] S) (s : W →ₗ[K] S) :
    finrank K (seam r s) =
    finrank K (ker r) + finrank K (ker s) +
    finrank K (range r ⊓ range s : Submodule K S) := by
  have m := (r.coprod (-s)).finrank_range_add_finrank_ker
  rw [range_coprod, range_neg, finrank_prod] at m
  have a := r.finrank_range_add_finrank_ker
  have b := s.finrank_range_add_finrank_ker
  have c := Submodule.finrank_sup_add_finrank_inf_eq (range r) (range s)
  unfold seam
  omega

variable [FiniteDimensional K S]

/-- The one-center maximum is a lower bound for every pair of traces,
    and equality is equivalent to pairwise transversality. -/
theorem seam_bound_iff (r : V →ₗ[K] S) (s : W →ₗ[K] S) :
    let bound := max (finrank K V + finrank K W - finrank K S)
      (finrank K (ker r) + finrank K (ker s))
    bound ≤ finrank K (seam r s) ∧
      (finrank K (seam r s) = bound ↔ transverse (range r) (range s)) := by
  dsimp only
  rw [seam_dim]
  have a := r.finrank_range_add_finrank_ker
  have b := s.finrank_range_add_finrank_ker
  have c := Submodule.finrank_sup_add_finrank_inf_eq (range r) (range s)
  have d := Submodule.finrank_le (range r ⊔ range s : Submodule K S)
  unfold transverse
  omega

/-- Single-center formula (3.2) with both defects. The integer a is arbitrary:
    it may be negative or exceed the seam dimension away from the critical twist. -/
theorem seam_defect (r : V →ₗ[K] S) (s : W →ₗ[K] S) (a : ℤ) (γ : ℕ)
    (hb : (finrank K W : ℤ) = (finrank K S : ℤ) - a + γ)
    (ht : transverse (range r) (range s)) :
    (finrank K (seam r s) : ℤ) =
      max ((finrank K V : ℤ) - a + γ)
        ((finrank K (ker r) : ℤ) + finrank K (ker s)) := by
  have h := (seam_bound_iff r s).2.mpr ht
  omega

/-- At a zero remainder, the inner trace is automatically full. -/
theorem seam_full_inner (r : V →ₗ[K] S) (s : W →ₗ[K] S)
    (hb : finrank K W = finrank K S) (hk : finrank K (ker s) = 0) :
    finrank K (seam r s) = finrank K V := by
  have m := (r.coprod (-s)).finrank_range_add_finrank_ker
  rw [range_coprod, range_neg, finrank_prod] at m
  have h := s.finrank_range_add_finrank_ker
  have a := Submodule.finrank_le (range r ⊔ range s : Submodule K S)
  have b : finrank K (range s) ≤ finrank K (range r ⊔ range s : Submodule K S) :=
    Submodule.finrank_mono le_sup_right
  unfold seam
  omega

end
end BiranII
