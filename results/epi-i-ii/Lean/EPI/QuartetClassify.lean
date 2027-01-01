import EPI.QuartetDiagram

/-! Recover the local diagram from the four input multiplicities. Equalities of opposite sums allow either choice. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

namespace Diagram

def Realizes (v : Diagram) (x y z t l p q r : ℕ) (star : Bool) : Prop :=
  v.x = x ∧ v.y = y ∧ v.z = z ∧ v.t = t ∧ v.l = l ∧
  v.p = p ∧ v.q = q ∧ v.r = r ∧ v.core.star = star

theorem of_star (x y z t l p q r : ℕ) (hl : l = (x+y+z+t+1)/2)
    (hp : x+y = l+p) (hq : x+z = l+q) (hr : x+t = l+r)
    (hd : p+q+r ≤ l) :
    ∃ v, Realizes v x y z t l p q r true := by
  by_cases he : x+y+z+t = 2*l
  · refine ⟨⟨.evenStar ((l-(p+q+r))/2),p,q,r⟩,?_⟩
    simp [Realizes,Diagram.x,Diagram.y,Diagram.z,Diagram.t,Diagram.l,Core.first,Core.last,Core.h,Core.b,Core.star]
    omega
  · refine ⟨⟨.oddStar ((l-(p+q+r))/2),p,q,r⟩,?_⟩
    simp [Realizes,Diagram.x,Diagram.y,Diagram.z,Diagram.t,Diagram.l,Core.first,Core.last,Core.h,Core.b,Core.star]
    omega

theorem of_triangle (x y z t l p q r : ℕ) (hl : l = (x+y+z+t+1)/2)
    (hp : x+y = l+p) (hq : x+z = l+q) (hr : y+z = l+r) :
    ∃ v, Realizes v x y z t l p q r false := by
  by_cases he : x+y+z+t = 2*l
  · refine ⟨⟨.evenTriangle t,p,q,r⟩,?_⟩
    simp [Realizes,Diagram.x,Diagram.y,Diagram.z,Diagram.t,Diagram.l,Core.first,Core.last,Core.h,Core.b,Core.star]
    omega
  · refine ⟨⟨.oddTriangle t,p,q,r⟩,?_⟩
    simp [Realizes,Diagram.x,Diagram.y,Diagram.z,Diagram.t,Diagram.l,Core.first,Core.last,Core.h,Core.b,Core.star]
    omega

theorem from_weights (x y z t : ℕ) (s : Bool) (h₁ : z+t ≤ x+y)
    (h₂ : y+t ≤ x+z) (h₃ : if s then y+z ≤ x+t else x+t ≤ y+z)
    (balanced : x ≤ y+z+t+1) :
    let l := (x+y+z+t+1)/2
    let r := (if s then x+t else y+z)-l
    ∃ v, Realizes v x y z t l (x+y-l) (x+z-l) r s := by
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte] at h₃ ⊢
    exact of_triangle x y z t _ _ _ _ rfl (by omega) (by omega) (by omega)
  · simp only [↓reduceIte] at h₃ ⊢
    exact of_star x y z t _ _ _ _ rfl (by omega) (by omega) (by omega) (by omega)

end Diagram

end
end EPI.Quartet
