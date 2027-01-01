import BiranIIBinomial
import BiranIITaylorFlag

/-! Removing factorials in order to descend the order of vanishing
    through each coordinate derivative. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  (T : Frame K A) (p : A →ₐ[K] K)

def lowDerivatives (r : ℕ) (a : A) : Prop :=
  ∀ i j : ℕ, i+j < r → p ((T.X ^ i) ((T.Y ^ j) a)) = 0

theorem raw_iff (a : A) (r : ℕ) :
    lowDerivatives T p r a ↔ ∀ j : ℕ, j < r → chartTaylor T p j a = 0 := by
  constructor
  · intro h j hj
    funext i
    rw [chart_taylor_apply,h _ _ (by rw [rev_total]; exact hj),zero_div]
    rfl
  · intro h i j hij
    let l : Fin (i+j+1) := ⟨i,by omega⟩
    have hl : l.rev.val = j := by
      have := rev_total l
      change i + l.rev.val = i+j at this
      omega
    have e := congrFun (h (i+j) hij) l
    rw [chart_taylor_apply,hl,Pi.zero_apply,div_eq_zero_iff] at e
    exact e.resolve_right (mul_ne_zero (factorial_cast_ne K l.val) (factorial_cast_ne K j))

omit [CharZero K] in
theorem low_derivatives_step {a : A} {r : ℕ} (h : lowDerivatives T p (r+1) a) :
    lowDerivatives T p r (T.X a) ∧ lowDerivatives T p r (T.Y a) := by
  constructor
  · intro i j hij
    have e := h (i+1) j (by omega)
    rw [pow_succ,mul_apply_eq_comp] at e
    have b : T.X ((T.Y^j) a) = (T.Y^j) (T.X a) :=
      congrArg (fun x : Module.End K A => x a) (T.comm.pow_right j).eq
    rwa [b] at e
  · intro i j hij
    have e := h i (j+1) (by omega)
    rwa [pow_succ T.Y j,mul_apply_eq_comp] at e

end
end BiranII
