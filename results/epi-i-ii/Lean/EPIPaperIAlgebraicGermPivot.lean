import EPIPaperIMarkedSmoothPolynomial
import EPI.ImplicitSeriesInverse

/-! Cut a free input coordinate while keeping the differential onto. -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Implicit
open EPI.Incidence.Coble.MarkedSmooth
open IsLocalRing
universe u
variable {K : Type u} [Field K] {ι κ : Type}
variable {F : κ → Expression ι} {x : ι → K}

def pin (F : κ → Expression ι) (j : ι) : Option κ → Expression ι :=
  fun r => r.elim (MvPolynomial.X (some j)) F

theorem pin_none (j : ι) (z : ι → K) :
    differential (pin F j) x z none = z j := by
  change (atValue 0 (vary x z) (MvPolynomial.X (some j))).snd = _
  rw [input]
  rfl

theorem pin_some (j : ι) (z : ι → K) (i : κ) :
    differential (pin F j) x z (some i) = differential F x z i := rfl

theorem cut (h : Function.Surjective (differential F x))
    (n : ¬ Function.Injective (differential F x)) :
    ∃ j, Function.Surjective (differential (pin F j) x) := by
  obtain ⟨a,b,p,t⟩ := Function.not_injective_iff.mp n
  obtain ⟨j,q⟩ := Function.ne_iff.mp t
  let z := a-b
  have k : z j ≠ 0 := sub_ne_zero.mpr q
  have m : differential F x z = 0 := by rw [show z = a-b from rfl,map_sub,p,sub_self]
  refine ⟨j,?_⟩
  intro y
  obtain ⟨w,r⟩ := h (y ∘ some)
  refine ⟨w + ((y none - w j) / z j) • z,funext ?_⟩
  rintro (_|i)
  · rw [pin_none,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ k,add_sub_cancel]
  rw [pin_some,map_add,map_smul,m,smul_zero,add_zero,r]
  rfl

end
end EPI.Incidence.Coble.AlgebraicGerm
