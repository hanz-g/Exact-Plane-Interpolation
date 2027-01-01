import EPI.AdjointQuotient

/-! Multiplication by a fixed polynomial subtracts the length of the
residual ideal. This is the local length formula for the obstruction. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable (A : Ideal (R K))

abbrev traceIdeal (f : R K) := A ⊔ Ideal.span {f}
abbrev residualIdeal (f : R K) := A.colon {f}

theorem residual_iff : u ∈ residualIdeal A f ↔ f*u ∈ A := by
  rw [residualIdeal,Submodule.mem_colon_singleton,smul_eq_mul,mul_comm]

def principalMap (f : R K) := (proj A).toLinearMap.comp (LinearMap.mulLeft K f)

theorem principal_range (f : R K) :
    range (principalMap A f) = imageOf A ((Ideal.span {f}).restrictScalars K) := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨f*x,Ideal.mem_span_singleton.mpr (dvd_mul_right ..),rfl⟩
  · rintro ⟨x,h,rfl⟩
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp (show x ∈ Ideal.span {f} from h)
    exact ⟨y,rfl⟩

theorem principal_kernel (f : R K) :
    ker (principalMap A f) = ker (proj (residualIdeal A f)).toLinearMap := by
  ext x
  rw [mem_ker,mem_ker]
  change proj A (f*x) = 0 ↔ proj (residualIdeal A f) x = 0
  rw [proj_zero,proj_zero,residual_iff]

theorem trace_length [Module.Finite K (R K ⧸ A)] (f : R K) :
    colength (traceIdeal A f) + colength (residualIdeal A f) = colength A := by
  have t := (principalMap A f).quotKerEquivRange.finrank_eq
  rw [principal_kernel,principal_range,
    ((proj (residualIdeal A f)).toLinearMap.quotKerEquivOfSurjective
      (Ideal.Quotient.mkₐ_surjective K _)).finrank_eq] at t
  exact (congrArg (colength (traceIdeal A f) + ·) t).trans (quotient_dim A _)

end
end EPI.Adjoint
