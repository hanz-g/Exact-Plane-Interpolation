import EPI.LineResidual

/-! One-variable restriction to the joining line and its two endpoint
orders. All statements use ordinary ideal powers, including order zero. -/
namespace EPI.PlaneLine
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter BiranII
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {p q r : K × K}

open Polynomial

def coord (a b : K) : K[X] := C a + X*C (b-a)

def restrict (p q : K × K) : R K →ₐ[K] K[X] :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then coord p.1 q.1 else coord p.2 q.2)

theorem restrict_x (p q : K × K) : restrict p q (MvPolynomial.X 0) = coord p.1 q.1 :=
  MvPolynomial.aeval_X _ _

theorem restrict_y (p q : K × K) : restrict p q (MvPolynomial.X 1) = coord p.2 q.2 :=
  MvPolynomial.aeval_X _ _

theorem restrict_C (p q : K × K) (a : K) : restrict p q (MvPolynomial.C a) = C a :=
  MvPolynomial.aeval_C _ _

def atTime (p q : K × K) (t : K) :=
  (p.1 + t*(q.1-p.1),p.2 + t*(q.2-p.2))

theorem value (p q : K × K) (f : R K) (t : K) :
    (restrict p q f).eval t = MvPolynomial.eval (markCoordinate (atTime p q t)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [restrict_C,eval_C,MvPolynomial.eval_C]
  | add f g hf hg => rw [map_add,eval_add,hf,hg,map_add]
  | mul_X f i hf =>
    rw [map_mul,eval_mul,hf,map_mul,MvPolynomial.eval_X]
    apply congrArg (MvPolynomial.eval (markCoordinate (atTime p q t)) f * ·)
    fin_cases i
    · change eval t (restrict p q (MvPolynomial.X 0)) = _
      rw [restrict_x,coord,eval_add,eval_mul,eval_C,eval_X,eval_C];rfl
    · change eval t (restrict p q (MvPolynomial.X 1)) = _
      rw [restrict_y,coord,eval_add,eval_mul,eval_C,eval_X,eval_C];rfl

theorem starts (p q : K × K) : atTime p q 0 = p := by simp [atTime]
theorem ends (p q : K × K) : atTime p q 1 = q := by simp [atTime]

theorem map_mark (p q : K × K) (t : K) :
    (markedIdeal (atTime p q t)).map (restrict p q).toRingHom ≤ Ideal.span {X-C t} := by
  refine Ideal.map_le_iff_le_comap.mpr ?_
  intro f h
  change restrict p q f ∈ Ideal.span {X-C t}
  rw [Ideal.mem_span_singleton,dvd_iff_isRoot,IsRoot.def,value]
  exact (MarkedCenter.vanishes _ _).mp h

theorem trace_order (p q : K × K) (t : K) {f : R K} {m : ℕ}
    (hf : f ∈ markedIdeal (atTime p q t)^m) : (X-C t)^m ∣ restrict p q f := by
  rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_pow]
  apply Ideal.pow_right_mono (map_mark p q t) m
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem (restrict p q).toRingHom hf

theorem endpoints {m n : ℕ} {f : R K} (a : f ∈ markedIdeal p^m) (b : f ∈ markedIdeal q^n) :
    (X-C (0:K))^m * (X-C 1)^n ∣ restrict p q f := by
  have c := isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (zero_ne_one : (0:K) ≠ 1)))
  exact c.pow.mul_dvd (trace_order p q 0 (by rwa [starts])) (trace_order p q 1 (by rwa [ends]))

theorem coord_bound (a b : K) : (coord a b).natDegree ≤ 1 := by
  apply (natDegree_add_le ..).trans
  exact max_le (by simp) ((natDegree_mul_C_le ..).trans_eq natDegree_X)

theorem bound (p q : K × K) {D : ℕ} {f : R K} (h : f.totalDegree ≤ D) :
    (restrict p q f).natDegree ≤ D := by
  have hr : f ∈ LinearMap.range (polynomial K (D+1)) := by
    rw [polynomial_range,MvPolynomial.mem_restrictTotalDegree]
    exact h
  obtain ⟨c,rfl⟩ := hr
  simp only [polynomial_apply,map_sum,map_mul,map_pow,restrict_C,restrict_x,restrict_y]
  refine natDegree_sum_le_of_forall_le _ _ fun t _ =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  have hx := Nat.mul_le_mul_left i.val (coord_bound p.1 q.1)
  have hy := Nat.mul_le_mul_left i.rev.val (coord_bound p.2 q.2)
  have := rev_total i
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add_right natDegree_mul_le _).trans
  rw [natDegree_C,natDegree_pow,natDegree_pow]
  omega

end
end EPI.PlaneLine
