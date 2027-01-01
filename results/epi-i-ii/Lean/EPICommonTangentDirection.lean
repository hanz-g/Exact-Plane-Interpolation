import EPIExceptionalAxisDegree

/-! One omitted direction can be used at every mark, for both curves. -/
namespace EPI.Incidence.Coble.TwoWeights.Radial
noncomputable section
set_option autoImplicit false
open MvPolynomial EPIOneMarkedRees EPI.PolynomialJet PlaneBlowup
open EPIShared.ActualAtSitesMatrix Image Bridge Smoothing Seam Cusp
universe u
variable {K : Type u} [Field K] {m : ℕ} {z : K × K} {f s : Bin K}
  {v : Ten → K × K} {A B : Div}

def directions (z : K × K) (m : ℕ) (f : Bin K) : Polynomial K :=
  onAxis K (strict z 1 m f)

theorem direction_degree : (directions z m f).natDegree ≤ m :=
  Polynomial.natDegree_le_of_degree_le (axis_bound _ _ _)

theorem axis_eval (t : K) (g : Bin K) :
    (onAxis K g).eval t = eval ![0,t] g := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [axis_C,Polynomial.eval_C,eval_C]
  | add a b ha hb => rw [map_add,Polynomial.eval_add,ha,hb,map_add]
  | mul_X a i ha =>
    rw [map_mul,Polynomial.eval_mul,ha,map_mul,eval_X]
    fin_cases i <;> simp [onAxis,aeval_X]

theorem direction_value (h : ExactOrder z f m) (t : K) :
    (directions z m f).eval t =
      eval (PlaneBlowup.ray 1 t) (EPI.Leading.top m (EPI.PolynomialJet.shift z f)) := by
  rw [directions,axis_eval]
  exact exceptional_value (w₀ := ![0,t]) 1 h.1 rfl

variable [Infinite K]
theorem direction_ne (h : ExactOrder z f m) : directions z m f ≠ 0 := by
  intro e
  have x := axis_sub (strict z 1 m f)
  rw [show onAxis K (strict z 1 m f) = 0 from e,map_zero,sub_zero] at x
  exact strict_misses_axis h 1 x

theorem common_direction (U : Actual v A f) (V : Actual v B s) (S : Finset K)
    (h : (∑ l, (ordersOf A l + ordersOf B l)) < S.card) :
    ∃ t ∈ S, ∀ l, (directions (v l) (ordersOf A l) f).eval t ≠ 0 ∧
      (directions (v l) (ordersOf B l) s).eval t ≠ 0 := by
  let P := fun l => directions (v l) (ordersOf A l) f * directions (v l) (ordersOf B l) s
  have n : (∏ l, P l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ =>
    mul_ne_zero (direction_ne (U.order l)) (direction_ne (V.order l))
  have d : (∏ l, P l).natDegree < S.card := lt_of_le_of_lt
    ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum
      (fun _ _ => Polynomial.natDegree_mul_le.trans (Nat.add_le_add direction_degree direction_degree)))) h
  classical
  obtain ⟨t,ht,hb⟩ := Finset.not_subset.mp
    (show ¬ S ⊆ (∏ l, P l).roots.toFinset from fun e =>
      (not_le.mpr d) ((Finset.card_le_card e).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))))
  have e : (∏ l, P l).eval t ≠ 0 :=
    fun w => hb (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots n).mpr w))
  rw [Polynomial.eval_prod,Finset.prod_ne_zero_iff] at e
  refine ⟨t,ht,fun l => ?_⟩
  simpa only [P,Polynomial.eval_mul,mul_ne_zero_iff] using e l (Finset.mem_univ _)

theorem pair_degree : (∑ l : Ten, (ordersOf fast l + ordersOf slow l)) = 231 := by
  simp [fast,slow,ordersOf,systemClass,Fin.sum_univ_succ]

theorem select_pair (U : Actual v fast f) (V : Actual v slow s) (S : Finset K)
    (h : 232 ≤ S.card) :
    ∃ t ∈ S, ∀ l, eval (PlaneBlowup.ray 1 t) (EPI.Leading.top (ordersOf fast l)
        (EPI.PolynomialJet.shift (v l) f)) ≠ 0 ∧
      eval (PlaneBlowup.ray 1 t) (EPI.Leading.top (ordersOf slow l)
        (EPI.PolynomialJet.shift (v l) s)) ≠ 0 := by
  obtain ⟨t,b,p⟩ := common_direction U V S (by rw [pair_degree]; exact h)
  refine ⟨t,b,fun l => ?_⟩
  rw [← direction_value (U.order l),← direction_value (V.order l)]
  exact p l

end
end EPI.Incidence.Coble.TwoWeights.Radial
