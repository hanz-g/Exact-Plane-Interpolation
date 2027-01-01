import EPI.QuartetClassify

/-! Removal of the three fixed components. The excess along each of the other two chosen edges is preserved by one division. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

variable {x y z t : ℕ}

theorem peel_if (h : General a b c d) (r : ℕ)
    (u : Marks a b c d x y z t f) (nz : f ≠ 0) (hb : 0 < r → f.totalDegree + r ≤ x+y) :
    ∃ g : R K, g ≠ 0 ∧ f = eqn a b ^ r * g ∧ g.totalDegree+r = f.totalDegree ∧
      Marks a b c d (x-r) (y-r) z t g := by
  by_cases e : 0 < r
  · exact peel_many h r u nz (hb e)
  · rw [show r = 0 from by omega]
    exact ⟨f,nz,by simp,rfl,u⟩

namespace Diagram
variable (v : Diagram)

def edge (a b c d : K × K) : R K := if v.core.star then eqn a d else eqn b c
def fixedDegree (j : ℕ) := (v.p-j) + (v.q-j) + (v.r-j)
def rest (j : ℕ) := v.l+j - v.fixedDegree j

def residual (a b c d : K × K) (j : ℕ) (g : R K) : Prop :=
  if v.core.star then
    Marks a b c d (v.x-(v.p-j)-(v.q-j)-(v.r-j)) (v.y-(v.p-j))
      (v.z-(v.q-j)) (v.t-(v.r-j)) g
  else
    Marks a b c d (v.x-(v.p-j)-(v.q-j)) (v.y-(v.p-j)-(v.r-j))
      (v.z-(v.q-j)-(v.r-j)) v.t g

theorem split_degree (j : ℕ) :
    v.l+j = (v.p-j) + ((v.q-j) + ((v.r-j) + v.rest j)) := by
  unfold rest fixedDegree l
  omega

theorem divide (h : General a b c d) (j : ℕ)
    (u : Marks a b c d v.x v.y v.z v.t f) (nz : f ≠ 0) (bnd : f.totalDegree ≤ v.l+j) :
    ∃ g : R K, f = eqn a b ^ (v.p-j) * (eqn a c ^ (v.q-j) * (v.edge a b c d ^ (v.r-j) * g)) ∧
      g.totalDegree ≤ v.rest j ∧ v.residual a b c d j g := by
  have hx : v.p + v.q ≤ v.x := by unfold x;omega
  have hy : v.p ≤ v.y := by unfold y;omega
  have hz : v.q ≤ v.z := by unfold z;omega
  obtain ⟨F,nF,eF,dF,uF⟩ := peel_if h (v.p-j) u nz (by have := v.ab;omega)
  obtain ⟨H,nH,eH,dH,uH⟩ := peel_if h.ac (v.q-j) uF.ac nF (by have := v.ac;omega)
  have hv := v.third
  have eq := v.split_degree j
  by_cases star : v.core.star = true
  · rw [ite_eq_left star] at hv
    obtain ⟨g,_,eg,dg,ug⟩ := peel_if h.ad (v.r-j) uH.ac.ad nH (by omega)
    refine ⟨g,?_,by omega,?_⟩
    · rw [eF,eH,eg,edge,ite_eq_left star]
    · rw [residual,ite_eq_left star]
      exact ug.ad
  · rw [ite_eq_right star] at hv
    obtain ⟨g,_,eg,dg,ug⟩ := peel_if h.bc (v.r-j) uH.ac.bc nH (by omega)
    refine ⟨g,?_,by omega,?_⟩
    · rw [eF,eH,eg,edge,ite_eq_right star]
    · rw [residual,ite_eq_right star]
      exact ug.of_bc

theorem residual_zero (g : R K) :
    v.residual a b c d 0 g ↔
    Marks a b c d v.core.first v.core.b v.core.b v.core.last g := by
  unfold residual x y z t
  cases hs : v.core.star <;> simp <;> apply iff_of_eq <;> congr 1 <;> omega

end Diagram

end
end EPI.Quartet
