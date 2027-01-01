import EPI.ConicTriangleSeed
import EPI.ConicExpansion

/-! Residual odd triangles for all orders. The sign alternation comes
from the value −1 of the regular unit in the parameter δ. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

namespace Triangle
variable (p x y z t : K)

theorem residual_expansion [Infinite K] (h : x ≠ y) (k : x ≠ z) (l : y ≠ z) (m : ℕ) :
    ∃ v : Fin m → K → R K, (∀ i, Family (v i)) ∧
      (∀ i, v i 0 = (-1:K)^(m-i.val) •
        (Star.cubic p x y z * (axis p^(degree 0 m-4-i.val)*X 1^i.val))) ∧
      ∀ f : forms K (degree 0 m), ∃ w : K → R K, Family w ∧
        ∀ᶠ t in cofinite,
          General (origin p) (B p x y z) (D p x y z) (point p x y z t) ∧
          Lift (origin p) (B p x y z) (D p x y z) (point p x y z t) 0 m f.val
            (termsAt m v (initialJet (m:=m) (e:=0) p f) t + w t) := by
  obtain ⟨v,r,g,a⟩ := (seed p x y z).expansion (p:=p) rfl rfl m
  refine ⟨v,r,?_,fun f => ?_⟩
  · intro i
    rw [g,show (seed p x y z).unit 0 = -1 from unit_initial x y z,inv_neg,inv_one]
    rfl
  · obtain ⟨w,s,b⟩ := a f
    exact ⟨w,s,(general p x y z h k l).and b⟩

end Triangle

end
end EPI.Quartet.Conic
