import EPI.CubicTrace
import EPI.PointOrder

/-! At a graph point the cubic is a local parameter. The substitution is
a polynomial shear preserving this same mark. Off the graph no order
is lost. -/
namespace EPI.Cubic
open MvPolynomial EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] (t : K)

theorem eval_curve (p : K × K) : eval (markCoordinate p) (curve K) = p.2 - p.1^3 := by
  rw [curve,map_sub,map_pow,eval_X,eval_X];rfl

theorem curve_mem : curve K ∈ markedIdeal (point t) := by
  rw [vanishes,eval_curve]
  exact sub_self _

def shear (b : R K) : R K →ₐ[K] R K :=
  aeval (fun i : Fin 2 => if i = 0 then X 0 else X 1 + b)

@[simp] theorem shear_x (b : R K) : shear b (X 0) = X 0 := aeval_X _ _
@[simp] theorem shear_y (b : R K) : shear b (X 1) = X 1 + b := aeval_X _ _
@[simp] theorem shear_C (b : R K) (a : K) : shear b (C a) = C a := aeval_C _ _

theorem shear_preserves {p : K × K} {b : R K} (hb : b ∈ markedIdeal p) :
    (markedIdeal p).map (shear b).toRingHom ≤ markedIdeal p := by
  refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  change shear b (markedGenerator p i) ∈ markedIdeal p
  rw [markedGenerator,map_sub,shear_C]
  fin_cases i
  · change shear b (X 0) - C p.1 ∈ _
    rw [shear_x]
    exact markedGenerator_mem p 0
  · change shear b (X 1) - C p.2 ∈ _
    rw [shear_y,add_sub_right_comm]
    exact add_mem (markedGenerator_mem p 1) hb

theorem shear_ideal {p : K × K} {b f : R K} {n : ℕ}
    (hb : b ∈ markedIdeal p) (hf : f ∈ markedIdeal p ^ n) :
    shear b f ∈ markedIdeal p ^ n := by
  apply Ideal.pow_right_mono (shear_preserves hb) n
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem (shear b).toRingHom hf

def offset : R K := X 0 ^ 3 - C (t^3)

theorem offset_mem : offset t ∈ markedIdeal (point t) := by
  rw [vanishes,offset,map_sub,map_pow,eval_X,eval_C]
  exact sub_self _

theorem inverse (f : R K) : shear (-(offset t)) (shear (offset t) f) = f := by
  have e : (shear (-(offset t))).comp (shear (offset t)) = AlgHom.id K (R K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change shear (-(offset t)) (shear (offset t) (X 0)) = X 0
      simp
    · change shear (-(offset t)) (shear (offset t) (X 1)) = X 1
      simp [offset]
      ring
  exact DFunLike.congr_fun e f

theorem coordinate : shear (offset t) (curve K) = markedGenerator (point t) 1 := by
  rw [curve,map_sub,map_pow,shear_x,shear_y,offset]
  change _ = X 1 - C (t^3)
  ring

theorem residual (f : R K) (m : ℕ) :
    curve K * f ∈ markedIdeal (point t) ^ (m+1) ↔ f ∈ markedIdeal (point t) ^ m := by
  constructor
  · intro h
    have hs := shear_ideal (offset_mem t) h
    rw [map_mul,coordinate,add_comm m 1] at hs
    have hc := centered_cancel_pow (point t) 1 m 1 (shear (offset t) f) (by rwa [pow_one])
    simpa only [inverse] using shear_ideal (neg_mem (offset_mem t)) hc
  · intro h
    rw [pow_succ']
    exact Ideal.mul_mem_mul (curve_mem t) h

theorem off_graph {p : K × K} (hp : p.2 ≠ p.1^3) (f : R K) (m : ℕ) :
    curve K * f ∈ markedIdeal p ^ m ↔ f ∈ markedIdeal p ^ m :=
  nonzero_cancel p (by rw [eval_curve];exact sub_ne_zero.mpr hp) m

end
end EPI.Cubic
