import EPI.CollisionCenter

/-! Simultaneous collision with a possibly different exponent at each center and unaltered singleton rows. -/
namespace EPI.Collision
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  {J : ∀ j, Layer K j →ₗ[K] Z} {k j : ℕ}

namespace Many
variable {I U : Type*} {Y : I → Type*}
    [AddCommGroup U] [Module K U] [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    (C : V →ₗ[K] U) (A : ∀ i, Center K V (Y i))

abbrev Target (U : Type*) := U × (∀ i, (A i).Target)

def raw := stationary C (fun d => LinearMap.pi (fun i => (A i).raw d))
def matrix := stationary C (fun d => LinearMap.pi (fun i => (A i).matrix d))

theorem central (x : V) : x ∈ ker (matrix C A 0) ↔ C x = 0 ∧
    ∀ i j, j < (A i).cut → (A i).outer j x ∈ symbolKernel (A i).jets j := by
  rw [matrix,stationary,ite_eq_left (show 0 = 0 from rfl),ker_prod,Submodule.mem_inf,
    mem_ker,mem_ker,funext_iff]
  simp only [pi_apply,Pi.zero_apply,← Center.central,mem_ker]

theorem linear (x : V) :
    matrix C A 1 x =
      (0,fun i => (A i).scale.speed • (A i).basis.reduced (A i).outer (A i).cut 1 x) := by
  simp only [matrix,stationary,one_ne_zero,↓reduceIte,Center.first]
  rfl

variable [Fintype I] [FiniteDimensional K V]

theorem kernel_eq (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L] :
    ker (genericMap L (raw C A)) = ker (genericMap L (matrix C A)) := by
  ext u
  rw [mem_ker,mem_ker,raw,matrix]
  unfold stationary
  rw [product_zero,product_zero,rows_family_iff,rows_family_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  exact SetLike.ext_iff.mp ((A i).kernel_eq L) u

theorem obstruction (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L] :
    finrank L (ker (genericMap L (raw C A))) + firstRank (matrix C A)
      ≤ finrank K (ker (matrix C A 0)) := by
  rw [kernel_eq C A L]
  exact first_obstruction L _

variable [FiniteDimensional K U] [∀ i, FiniteDimensional K (Y i)]

omit [FiniteDimensional K V] in
theorem target_rank :
    finrank K (U × (∀ i, (A i).Target)) = finrank K U + ∑ i, finrank K (Y i) := by
  rw [Module.finrank_prod,finrank_pi_fintype]
  exact congrArg (finrank K U + ·) (Finset.sum_congr rfl fun i _ => (A i).target_rank)

theorem index :
    finrank K (ker (matrix C A 0)) + (finrank K U + ∑ i, finrank K (Y i)) =
    finrank K V + finrank K ((U × (∀ i, (A i).Target)) ⧸ range (matrix C A 0)) := by
  have e := (matrix C A 0).finrank_range_add_finrank_ker
  have p := (range (matrix C A 0)).finrank_quotient_add_finrank
  have t := target_rank (U:=U) (K:=K) A
  change finrank K ((U × (∀ i, (A i).Target)) ⧸ range (matrix C A 0)) +
      finrank K (range (matrix C A 0)) = finrank K (U × (∀ i, (A i).Target)) at p
  omega

end Many

end
end EPI.Collision
