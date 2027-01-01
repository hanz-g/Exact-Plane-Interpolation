import BiranIITangentPair
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! No independent tangent-test hypothesis is required when the
    dimension of all tangent spaces is known to be two. -/
namespace BiranII
open Module LinearMap
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
  (p : A →ₐ[K] K)

def dimensionTwo (p : A →ₐ[K] K) : Prop :=
  FiniteDimensional K (tangent p) ∧ finrank K (tangent p) = 2

theorem tangent_rank (h : dimensionTwo p) :
    finrank K (tangent p) = finrank K (K × K) := by
  rw [h.2,Module.finrank_prod,Module.finrank_self]

theorem dual_linear_is_injective {U : Type u} [AddCommGroup U] [Module K U]
    (h : FiniteDimensional K U ∧ finrank K U = 2) (L : U →ₗ[K] K × K) :
    Function.Surjective L → Function.Injective L := by
  let _ : FiniteDimensional K U := h.1
  have a : finrank K U = finrank K (K × K) := by
    rw [h.2,Module.finrank_prod,Module.finrank_self]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank a (f := L)).mpr

theorem dual_pair_is_injective (h : dimensionTwo p) (x y : A)
    (s : Function.Surjective (tangentPair p x y)) :
    Function.Injective (tangentPair p x y) :=
  dual_linear_is_injective (U := tangent p) (K := K) h (tangentPair p x y) s

theorem dual_pair_zero (x y : A) (d : tangent p)
    (hx : d.val x = 0) (hy : d.val y = 0) :
    tangentPair p x y d = tangentPair p x y 0 := by
  rw [map_zero]
  change (d.val x,d.val y) = (0,0)
  rw [hx,hy]

theorem dual_pair_test (x y : A) (hi : Function.Injective (tangentPair p x y)) :
    tangentTest p x y := by
  intro δ hδ hx hy t
  let D : tangent p := ⟨δ,hδ⟩
  have g : D = 0 := hi (dual_pair_zero p x y D hx hy)
  change D.val t = 0
  rw [g]
  rfl

theorem dual_unique (h : dimensionTwo p) (x y : A)
    (s : Function.Surjective (tangentPair p x y)) : tangentTest p x y :=
  dual_pair_test p x y (dual_pair_is_injective p h x y s)

end
end BiranII
