import BiranIIPencilDegree
import BiranIIPlaneFunctions

/-! Coordinates on the ordinary projective charts around infinity.
The common homogeneous factor is retained even at a base degree
larger than the polynomial's actual degree. -/
namespace BiranII
noncomputable section
variable {K : Type*} [Field K] {d : ℕ}

def chartDirection (τ : Bool) (u : K) : K × K := if τ then (u,1) else (1,u)

def extensionForm (c : Lower K (d+1)) (τ : Bool) (p : K × K) : K :=
  ∑ i, homValue (c i) (chartDirection τ p.1) * p.2^i.rev.val

theorem extension_finite (c : Lower K (d+1)) (τ : Bool) :
    finitePlane (extensionForm c τ) := by
  cases τ with
  | false =>
    have h : extensionForm c false =
        ∑ i : Fin (d+1), ∑ j : Fin (i.val+1), fun p : K × K =>
          c i j * p.1^j.rev.val * p.2^i.rev.val := by
      funext p
      simp [extensionForm,homValue,chartDirection,Finset.sum_apply,Finset.sum_mul]
    rw [h]
    exact finite_plane_sum _ _ fun _ _ => finite_plane_sum _ _ fun _ _ => finite_monomial _ _ _
  | true =>
    have h : extensionForm c true =
        ∑ i : Fin (d+1), ∑ j : Fin (i.val+1), fun p : K × K =>
          c i j * p.1^j.val * p.2^i.rev.val := by
      funext p
      simp [extensionForm,homValue,chartDirection,Finset.sum_apply,Finset.sum_mul]
    rw [h]
    exact finite_plane_sum _ _ fun _ _ => finite_plane_sum _ _ fun _ _ => finite_monomial _ _ _

theorem extension_transition (c : Lower K (d+1)) (τ : Bool) (u v : K) (h : v ≠ 0) :
    extensionForm c τ (u,v) = v^d * planeValue c (v⁻¹ • chartDirection τ u) := by
  rw [extensionForm,planeValue,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change homValue (c i) (chartDirection τ u) * v^i.rev.val = _
  rw [hom_smul,← mul_assoc,inv_pow]
  have e : v^d * (v^i.val)⁻¹ = v^i.rev.val := by
    have g : v^d = v^i.val * v^i.rev.val := by rw [← pow_add,rev_total]
    rw [g,mul_comm (v^i.val),mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ h),mul_one]
  rw [e,mul_comm]

theorem extension_top (c : Lower K (d+1)) (τ : Bool) (u : K) :
    extensionForm c τ (u,0) = homValue (c (Fin.last d)) (chartDirection τ u) := by
  rw [extensionForm,Finset.sum_eq_single (Fin.last d)]
  · simp
  · intro i _ hi
    have e : i.rev.val ≠ 0 := by
      intro g
      exact hi (Fin.ext ((Nat.add_zero i.val).symm.trans (g ▸ rev_total i)))
    rw [zero_pow e,mul_zero]
  · simp

end
end BiranII
