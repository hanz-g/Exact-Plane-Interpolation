import EPI.AdjointLower

/-! Length under passage to a larger ideal. Identify the exact dimension
removed by imposing the second ideal. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {A B C : Ideal (R K)}

abbrev reduce (p : A ≤ B) := (Ideal.Quotient.factorₐ K p).toLinearMap

theorem reduce_apply (p : A ≤ B) (u : R K) : reduce p (proj A u) = proj B u := rfl

theorem reduce_onto (p : A ≤ B) : Function.Surjective (reduce p) :=
  Ideal.Quotient.factor_surjective p

theorem cofinite [Module.Finite K (R K ⧸ A)] (p : A ≤ B) :
    Module.Finite K (R K ⧸ B) :=
  Module.Finite.of_surjective (reduce p) (reduce_onto p)

theorem shorter [Module.Finite K (R K ⧸ A)] (p : A ≤ B) : colength B ≤ colength A :=
  LinearMap.finrank_le_finrank_of_surjective (reduce_onto p)

variable (A B)

theorem class_ideal :
    ker (reduce (show A ≤ A ⊔ B from le_sup_left)) = imageOf A (B.restrictScalars K) := by
  ext u
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K A u
  rw [mem_ker,reduce_apply,proj_zero,Submodule.mem_sup]
  constructor
  · rintro ⟨y,p,z,q,rfl⟩
    refine ⟨z,q,?_⟩
    change proj A z = proj A (y+z)
    rw [map_add,(proj_zero A).mpr p,zero_add]
  · rintro ⟨z,p,q⟩
    have t : proj A z = proj A x := q
    exact ⟨x-z,Ideal.Quotient.eq.mp t.symm,z,p,sub_add_cancel ..⟩

theorem quotient_dim [Module.Finite K (R K ⧸ A)] :
    colength (A ⊔ B) + finrank K (imageOf A (B.restrictScalars K)) = colength A := by
  have x := (reduce (show A ≤ A ⊔ B from le_sup_left)).finrank_range_add_finrank_ker
  rw [class_ideal,range_eq_top.mpr (reduce_onto _),finrank_top] at x
  exact x

end
end EPI.Adjoint
