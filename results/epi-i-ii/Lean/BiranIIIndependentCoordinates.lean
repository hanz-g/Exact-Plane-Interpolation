import BiranIIDualUnique

/-! Choose a pair of global functions by testing a basis of the
    two-dimensional tangent space at just the collision centre. -/
namespace BiranII
open Module LinearMap
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
  (p : A →ₐ[K] K)

theorem dual_linear_basis {U : Type u} [AddCommGroup U] [Module K U]
    (h : FiniteDimensional K U ∧ finrank K U = 2) :
    Nonempty (U ≃ₗ[K] K × K) := by
  let _ : FiniteDimensional K U := h.1
  have a : finrank K U = finrank K (K × K) := by
    rw [h.2,Module.finrank_prod,Module.finrank_self]
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq a

theorem independent_coordinates (h : dimensionTwo p) :
    ∃ (x y : A) (D E : tangent p),
      D.val x * E.val y - D.val y * E.val x ≠ 0 := by
  obtain ⟨L⟩ := dual_linear_basis (U := tangent p) (K := K) h
  let D := L.symm (1,0)
  let E := L.symm (0,1)
  have hD : L D = (1,0) := L.apply_symm_apply _
  have hE : L E = (0,1) := L.apply_symm_apply _
  obtain ⟨x,hx⟩ : ∃ x : A, D.val x ≠ 0 := by
    by_contra! g
    have hz : D = 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      exact g
    rw [hz,map_zero] at hD
    exact zero_ne_one (congrArg Prod.fst hD : (0:K) = 1)
  by_contra! h0
  have eq : D.val x • E = E.val x • D := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    change D.val x * E.val y = E.val x * D.val y
    rw [mul_comm (E.val x)]
    exact sub_eq_zero.mp (h0 x y D E)
  have t := congrArg L eq
  rw [map_smul,map_smul,hD,hE] at t
  have ht := congrArg Prod.snd t
  change D.val x * 1 = E.val x * 0 at ht
  exact hx (by simpa only [mul_one,mul_zero] using ht)

end
end BiranII
