import EPI.ConicStarSeed
import EPI.ConicExpansion

/-! Polar expansion of every residual odd star. The three slopes are
fixed and arbitrary distinct elements. All h+1 input coefficients are
allowed to vary, with exactly the first m supplying the possible poles. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

namespace Star
variable (p x y z t : K)

theorem residual_expansion [Infinite K] (h : x ≠ y) (k : x ≠ z) (l : y ≠ z) (m : ℕ) :
    ∃ v : Fin m → K → R K, (∀ i, Family (v i)) ∧
      (∀ i, v i 0 = cubic p x y z * (axis p^(degree 1 m-4-i.val)*X 1^i.val)) ∧
      ∀ f : forms K (degree 1 m), ∃ w : K → R K, Family w ∧
        ∀ᶠ t in cofinite,
          General (origin p) (point p x y z t) (point p y z x t) (point p z x y t) ∧
          Lift (origin p) (point p x y z t) (point p y z x t) (point p z x y t) 1 m f.val
            (termsAt m v (initialJet (m:=m) (e:=1) p f) t + w t) := by
  obtain ⟨v,r,g,a⟩ := (seed p x y z).expansion (p:=p) rfl rfl m
  refine ⟨v,r,?_,fun f => ?_⟩
  · intro i
    rw [g,show (seed p x y z).unit 0 = 1 from rfl,inv_one,one_pow,one_smul]
    rfl
  · obtain ⟨w,s,b⟩ := a f
    exact ⟨w,s,(general p x y z h k l).and b⟩

end Star

end
end EPI.Quartet.Conic
