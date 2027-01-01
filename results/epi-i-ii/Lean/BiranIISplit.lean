import BiranIITail

/-! Identifications of the two adjacent degrees with the ordinary jet tests. -/
namespace BiranII
open Module LinearMap Polynomial
noncomputable section
variable {K : Type*} [Field K] {ι : Type*} {k d : ℕ}

theorem split_sites (n : ι → ℕ) (p : ι → K × K) (c : Lower K (k+1)) :
    atSites n p (k+1) c = (atSites n p k).coprod (layerAt n p k)
      (fun i => c i.castSucc,c (Fin.last k)) := by
  rw [site_sum, Fin.sum_univ_castSucc, coprod_apply, site_sum]
  rfl

theorem bubble_onto (n : ι → ℕ) (p : ι → K × K)
    (h : Function.Surjective (atSites n p (k+1))) :
    Function.Surjective ((atSites n p k).coprod (layerAt n p k)) := by
  intro z
  obtain ⟨c,rfl⟩ := h z
  exact ⟨_, (split_sites n p c).symm⟩

theorem low_next (c : Lower K d) (k : ℕ) :
    lowPart K d (k+1) c = 0 ↔ lowPart K d k c = 0 ∧ layerOf K d k c = 0 := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h i.castSucc, congrFun h (Fin.last k)⟩
  · rintro ⟨h,g⟩
    funext i
    exact Fin.lastCases g (fun j => congrFun h j) i

theorem origin_line [Infinite K] (c : Lower K d) (w : K × K) :
    planeLine 0 w c = ∑ i, C (homValue (c i) w) * X^i.val := by
  apply Polynomial.funext
  intro t
  simp only [planeLine_eval,zero_add,planeValue,hom_smul,eval_finsetSum,
    eval_mul,eval_C,eval_pow,eval_X]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem origin_coeff [Infinite K] (c : Lower K d) (w : K × K) (m : ℕ) :
    (planeLine 0 w c).coeff m = homValue (layerOf K d m c) w := by
  rw [origin_line,finsetSum_coeff]
  by_cases h : m < d
  · let i : Fin d := ⟨m,h⟩
    rw [Finset.sum_eq_single i]
    · rw [coeff_C_mul_X_pow,ite_eq_left (show m = i.val from rfl)]
      exact congrArg (fun x => homValue x w) (layer_in c i).symm
    · intro j _ hj
      exact (coeff_C_mul_X_pow _ _ _).trans (ite_eq_right (fun e => hj (Fin.ext e.symm)))
    · simp
  · rw [layer_out c (Nat.le_of_not_gt h)]
    change _ = valueMap K m w 0
    rw [map_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega : m ≠ i.val)]

theorem jet_origin [Infinite K] (d k : ℕ) :
    truncatedJet (0 : K × K) k d = lowPart K d k := by
  apply LinearMap.ext
  intro c
  funext i
  rw [← sub_eq_zero]
  apply (hom_zero_iff _).mpr
  intro w
  change valueMap K i.val w _ = 0
  rw [map_sub,sub_eq_zero]
  exact (planeLine_coeff 0 w c k i).symm.trans (origin_coeff c w i.val)

variable {V : Type*} [AddCommGroup V] [Module K V]

theorem outer_next (F : V →ₗ[K] Lower K d) (k : ℕ) :
    ker (((lowPart K d k).comp F).prod ((layerOf K d k).comp F)) =
      ker ((lowPart K d (k+1)).comp F) := by
  rw [LinearMap.ker_prod]
  ext x
  simp only [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.comp_apply,low_next]

theorem raw_at_sites [Infinite K] (F : V →ₗ[K] Lower K d) (k : ℕ)
    (n : ι → ℕ) (p : ι → K × K) (a b t : K) (ht : t ≠ 0) {u : K} (hu : u ≠ 0) :
    ker (raw ((lowPart K d k).comp F) ((atSites n p k).comp (moveLower k a b t ht).toLinearMap)
      (fun s => (tailSeries d k n p a b t ht s).comp F) u) =
      ker ((atSites n (zoom u (pointMotion a b t ht).symm ∘ p) d).comp F) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply,← zoom_sites n p a b t ht hu,
    full_series (F x) k]
  rfl

end
end BiranII
