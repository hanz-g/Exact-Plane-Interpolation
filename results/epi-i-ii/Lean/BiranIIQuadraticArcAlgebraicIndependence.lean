import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! The affine coordinate functions of a genuine quadratic arc remain
algebraically independent over the coefficient field. Its first-order
direction is in that field; the second-order drift is independent there,
and the same generic parameter is transcendental over the drift field. -/
namespace BiranII.QuadraticArcAlgebraicIndependence
open scoped Polynomial
set_option autoImplicit false
noncomputable section

universe u v w z
variable {k₀ : Type u} {k : Type v} {F : Type w} {ι : Type z}
variable [Field k₀] [Field k] [Field F]
variable [Algebra k₀ k] [Algebra k F] [Algebra k₀ F] [IsScalarTower k₀ k F]

theorem quadratic_arc_coordinates_algebraicIndependent
    (q : ι → k₀) (b : ι → k) (t : F)
    (hb : AlgebraicIndependent k₀ b) (ht : Transcendental k t) :
    AlgebraicIndependent k₀
      (fun i => t * algebraMap k₀ F (q i) + t^2 * algebraMap k F (b i)) := by
  let y : Unit → F := fun _ => t
  have hy : AlgebraicIndependent k y :=
    algebraicIndependent_unique_type_iff.mpr ht
  let bF : ι → F := fun i => algebraMap k F (b i)
  have hjoint : AlgebraicIndependent k₀ (Sum.elim y bF) :=
    AlgebraicIndependent.sumElim_comp hb hy
  have hswap : AlgebraicIndependent k₀ (Sum.elim bF y) := by
    have heq : (Sum.elim y bF) ∘ (Equiv.sumComm ι Unit) = Sum.elim bF y := by
      funext i
      cases i <;> rfl
    rw [← heq]
    exact hjoint.comp _ (Equiv.sumComm ι Unit).injective
  let S : Subalgebra k₀ F := Algebra.adjoin k₀ (Set.range y)
  have hbS : AlgebraicIndependent S bF :=
    (AlgebraicIndependent.sumElim_iff.mp hswap).2
  let τ : S := ⟨t, Algebra.subset_adjoin ⟨(), rfl⟩⟩
  have hτ : τ ≠ 0 := by
    intro h
    exact ht.ne_zero (congrArg Subtype.val h)
  let f (i : ι) : Polynomial S :=
    Polynomial.C (τ^2) * Polynomial.X + Polynomial.C (τ * algebraMap k₀ S (q i))
  have hdeg (i : ι) : (f i).natDegree = 1 := by
    simp only [f, Polynomial.natDegree_add_C,
      Polynomial.natDegree_C_mul_X _ (pow_ne_zero 2 hτ)]
  have hdegNe (i : ι) : (f i).natDegree ≠ 0 := by
    rw [hdeg i]
    exact one_ne_zero
  have hfNe (i : ι) : f i ≠ 0 := by
    intro h
    exact hdegNe i (by simp [h])
  have hf (i : ι) : Transcendental S (f i) :=
    Polynomial.transcendental (f i) (hdegNe i)
      (mem_nonZeroDivisors_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hfNe i)))
  have ha : AlgebraicIndependent S (fun i => Polynomial.aeval (bF i) (f i)) :=
    hbS.polynomial_aeval_of_transcendental hf
  have ha₀ : AlgebraicIndependent k₀ (fun i => Polynomial.aeval (bF i) (f i)) :=
    AlgebraicIndependent.restrictScalars (RingHom.injective (algebraMap k₀ S)) ha
  have hRead : (fun i => Polynomial.aeval (bF i) (f i)) =
      (fun i => t * algebraMap k₀ F (q i) + t^2 * algebraMap k F (b i)) := by
    funext i
    simp only [f, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change t^2 * algebraMap k F (b i) + t * algebraMap k₀ F (q i) = _
    exact add_comm _ _
  exact hRead ▸ ha₀

end
end BiranII.QuadraticArcAlgebraicIndependence
