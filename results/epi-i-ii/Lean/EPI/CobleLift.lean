import EPI.CobleBezout

/-! An explicit homogeneous lift in every degree and uniqueness by the dimensions of the two polynomial spaces. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {p : K × K} {f g : R K} {m n : ℕ}

open Image
variable {F : H 3 K} {x : Point K}

open Module BiranII

theorem lift_form (h : f.totalDegree ≤ n) :
    ∃ G : H 3 K, G.IsHomogeneous n ∧ affine G = f := by
  have t : f ∈ LinearMap.range (polynomial K (n+1)) := by
    rw [polynomial_range,mem_restrictTotalDegree]
    exact h
  obtain ⟨c,rfl⟩ := t
  let G : H 3 K := ∑ k : Fin (n+1), ∑ i : Fin (k.val+1),
    C (c k i) * MvPolynomial.X 1 ^ i.val * MvPolynomial.X 2 ^ i.rev.val * MvPolynomial.X 0 ^ (n-k.val)
  refine ⟨G,?_,?_⟩
  · unfold G
    refine IsHomogeneous.sum _ _ _ fun k _ => IsHomogeneous.sum _ _ _ fun i _ => ?_
    have e := ((isHomogeneous_C_mul_X_pow (c k i) (1 : Fin 3) i.val).mul
      (isHomogeneous_X_pow 2 i.rev.val)).mul (isHomogeneous_X_pow 0 (n-k.val))
    rwa [rev_total,Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)] at e
  rw [polynomial_apply]
  simp [G,affine,MvPolynomial.algebraMap_eq]

def dehom (K : Type*) [Field K] (n : ℕ) :
    forms K 3 n →ₗ[K] restrictTotalDegree (Fin 2) K n :=
  (affine.toLinearMap.domRestrict _).codRestrict _ fun p =>
    by rw [mem_restrictTotalDegree]; exact affine_degree p.property

theorem affine_unique {G : H 3 K} (u : F.IsHomogeneous n) (v : G.IsHomogeneous n)
    (h : affine F = affine G) : F = G := by
  have e : finrank K (forms K 3 n) = finrank K (restrictTotalDegree (Fin 2) K n) := by
    rw [plane_size,← (bounded K n).finrank_eq,lower_dimension,tri_formula]
  have inj : Function.Injective (dehom K n) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mpr
    intro p
    have w := p.property
    rw [mem_restrictTotalDegree] at w
    obtain ⟨A,t,l⟩ := lift_form w
    exact ⟨⟨A,t⟩,Subtype.ext l⟩
  exact congrArg Subtype.val (inj (a₁:=⟨F,u⟩) (a₂:=⟨G,v⟩) (Subtype.ext h))

end
end EPI.Incidence.Coble
