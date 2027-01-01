import EPI.MarkedCenter

/-! Two elementary local facts used for residual systems. Vanishing at
the marked point is membership in its ideal, and multiplication by a
function nonzero there preserves every order. -/
namespace EPI.MarkedCenter
open MvPolynomial EPIOneMarkedRees EPI.PolynomialJet
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] (p : K × K)

theorem eval_difference (f : R K) :
    f - C (eval (markCoordinate p) f) ∈ markedIdeal p := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eval_C,sub_self];exact zero_mem _
  | add f g hf hg =>
    rw [map_add,map_add,add_sub_add_comm]
    exact add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul,map_mul,eval_X]
    let c : R K := C (eval (markCoordinate p) f)
    have e : f * X i - c * C (markCoordinate p i) =
        (f-c)*X i + c*markedGenerator p i := by
      unfold markedGenerator
      ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ hf)
      (Ideal.mul_mem_left _ _ (markedGenerator_mem p i))

theorem vanishes (f : R K) : f ∈ markedIdeal p ↔ eval (markCoordinate p) f = 0 := by
  refine ⟨eval_zero p,fun h => ?_⟩
  simpa only [h,map_zero,sub_zero] using eval_difference p f

theorem nonvanishing_coprime {g : R K} (h : eval (markCoordinate p) g ≠ 0) :
    IsCoprime (markedIdeal p) (Ideal.span {g}) := by
  let c : R K := C (eval (markCoordinate p) g)⁻¹
  have hc : 1 - c*g ∈ markedIdeal p := by
    rw [vanishes,map_sub,map_one,map_mul,show eval (markCoordinate p) c = (eval (markCoordinate p) g)⁻¹ from eval_C _,
      inv_mul_cancel₀ h,sub_self]
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨_,hc,_,Ideal.mul_mem_left _ c (Ideal.subset_span (Set.mem_singleton g)),sub_add_cancel _ _⟩

theorem nonzero_cancel {g f : R K} (h : eval (markCoordinate p) g ≠ 0) (m : ℕ) :
    g*f ∈ markedIdeal p ^ m ↔ f ∈ markedIdeal p ^ m := by
  refine ⟨fun hh => cancel_power (r := 1) (nonvanishing_coprime p h) ?_,
    Ideal.mul_mem_left _ _⟩
  rwa [pow_one]

end
end EPI.MarkedCenter
