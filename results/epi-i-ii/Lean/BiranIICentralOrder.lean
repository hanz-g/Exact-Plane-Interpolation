import BiranIIPlaneOrder

/-! Conversely, vanishing jets put every surviving summand in an
appropriate product of powers of the two coordinate differences. -/
namespace BiranII
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [Infinite K] (p : K × K)

theorem central_missing {d n : ℕ} (c : Lower K d)
    (h : vanishes n p (planeValue c)) (i : Fin d) (hi : i.val < n) :
    truncatedJet p d d c i = 0 := by
  have e := (jet_zero_iff n p c).mpr h
  apply (hom_zero_iff _).mpr
  intro w
  rw [← planeLine_coeff p w c d i,planeLine_coeff p w c n (⟨i.val,hi⟩ : Fin n),e]
  exact (valueMap K i.val w).map_zero

theorem central_order {a : planeRing K} {n : ℕ} (h : vanishes n p a.val) :
    a ∈ atPoint (affineEvaluation p) ^ n := by
  obtain ⟨d,c,hc⟩ := (show finitePlane a.val from a.property)
  rw [← hc] at h
  rw [central_expansion p hc]
  refine Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ => ?_))
  by_cases hi : i.val < n
  · rw [central_missing p c h i hi,Pi.zero_apply,map_zero,zero_mul,zero_mul]
    exact zero_mem _
  rw [mul_assoc]
  apply Ideal.mul_mem_left
  apply Ideal.pow_le_pow_right (show n ≤ j.val+j.rev.val by rw [rev_total];omega)
  rw [pow_add]
  have e := axes_vanish p
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow e.1 _) (Ideal.pow_mem_pow e.2 _)

theorem plane_ideal_iff (a : planeRing K) (n : ℕ) :
    a ∈ atPoint (affineEvaluation p)^n ↔ vanishes n p a.val :=
  ⟨plane_order p,central_order p⟩

end
end BiranII
