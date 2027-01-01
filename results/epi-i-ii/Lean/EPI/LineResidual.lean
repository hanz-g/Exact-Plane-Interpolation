import EPI.PlaneLine

/-! One factor of a line through a point lowers its ordinary order by
exactly one. Vertical lines are included. -/
namespace EPI.PlaneLine
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter BiranII
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {p q r : K × K}

open MvPolynomial EPI.Cubic
variable {m : ℕ} {f : R K}

theorem drop_constant {a : K} (ha : a ≠ 0) (hf : C a * f ∈ markedIdeal p ^ m) :
    f ∈ markedIdeal p ^ m :=
  (nonzero_cancel p (by rw [eval_C];exact ha) m).mp hf

def tilt (p : K × K) (a : K) : R K := C a * (X 0 - C p.1)

theorem tilt_mem (p : K × K) (a : K) : tilt p a ∈ markedIdeal p :=
  Ideal.mul_mem_left _ _ (markedGenerator_mem p 0)

theorem untilt (p : K × K) (a : K) (f : R K) :
    shear (-(tilt p a)) (shear (tilt p a) f) = f := by
  have e : (shear (-(tilt p a))).comp (shear (tilt p a)) = AlgHom.id K (R K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change shear (-(tilt p a)) (shear (tilt p a) (X 0)) = X 0
      simp
    · change shear (-(tilt p a)) (shear (tilt p a) (X 1)) = X 1
      simp [tilt]
  exact DFunLike.congr_fun e f

theorem drop (hne : p ≠ q) (h : eqn p q * f ∈ markedIdeal p ^ (m+1)) :
    f ∈ markedIdeal p ^ m := by
  by_cases dx : q.1-p.1 = 0
  · have dy : q.2-p.2 ≠ 0 :=
      fun e => hne (Prod.ext (sub_eq_zero.mp dx).symm (sub_eq_zero.mp e).symm)
    rw [eqn,dx,map_zero,zero_mul,zero_sub,neg_mul,mul_assoc] at h
    have b := drop_constant dy (neg_mem_iff.mp h)
    apply centered_cancel_pow p 0 m 1 f
    rw [pow_one,add_comm 1 m]
    exact b
  let a := (q.2-p.2)/(q.1-p.1)
  have al : (q.1-p.1)*a = q.2-p.2 := mul_div_cancel₀ _ dx
  have e : shear (tilt p a) (eqn p q) = C (q.1-p.1) * markedGenerator p 1 := by
    simp only [eqn,map_sub,map_mul,shear_C,shear_x,shear_y]
    change _ = _ * (X 1 - C p.2)
    have ce := congrArg (C (σ:=Fin 2)) al
    simp only [map_mul,map_sub] at ce
    unfold tilt
    linear_combination (X 0-C p.1) * ce
  have hs := shear_ideal (tilt_mem p a) h
  rw [map_mul,e,mul_assoc] at hs
  have b := drop_constant dx hs
  have c := centered_cancel_pow p 1 m 1 (shear (tilt p a) f)
    (by rw [pow_one,add_comm 1 m];exact b)
  simpa only [untilt] using shear_ideal (neg_mem (tilt_mem p a)) c

theorem drop_right (hne : p ≠ q) (h : eqn p q * f ∈ markedIdeal q ^ (m+1)) :
    f ∈ markedIdeal q ^ m := by
  apply drop hne.symm
  rw [flip,neg_mul] at h
  exact neg_mem_iff.mp h

theorem off (h : area p q r ≠ 0) (m : ℕ) :
    eqn p q * f ∈ markedIdeal r ^ m ↔ f ∈ markedIdeal r ^ m :=
  nonzero_cancel r (by rw [eval_eqn];exact h) m

end
end EPI.PlaneLine
