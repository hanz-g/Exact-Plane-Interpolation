import EPI.DirectionsPlane

/-! The clipped ordinary and infinitely near orders as a filtration of
binary forms. A raised center uses truncating subtraction on each direction. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap
namespace Cluster
variable (o : Cluster K)

structure Orders where
  l : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  deriving DecidableEq

namespace Orders
variable (w : Orders)

def up : Orders := ⟨w.l+1,w.p-1,w.q-1,w.r-1⟩
def down : Orders := ⟨w.l-1,w.p+1,w.q+1,w.r+1⟩
def deg (t : ℕ) := (w.p-t)+(w.q-t)+(w.r-t)

def divisor (t : ℕ) : R K :=
  top 1 (eqn o.a o.b)^(w.p-t) * (top 1 (eqn o.a o.c)^(w.q-t) *
    top 1 (o.v.edge o.a o.b o.c o.d)^(w.r-t))

def rowSpace (j : ℕ) : Submodule K (R K) :=
  if j < w.l then ⊥ else
    multiple (w.divisor o (j-w.l)) (forms K (j-w.deg (j-w.l)))

theorem up_far (j : ℕ) (h : j ≠ w.l) : w.up.rowSpace o j = w.rowSpace o j := by
  by_cases a : j < w.l
  · rw [rowSpace,rowSpace,ite_eq_left a,ite_eq_left (show j < w.up.l by simp [up];omega)]
  have l (u : ℕ) : u-1-(j-(w.l+1)) = u-(j-w.l) := by omega
  simp only [rowSpace,up,ite_eq_right a,ite_eq_right (show ¬ j < w.l+1 by omega),
    divisor,deg,l]

theorem down_far (hl : 0 < w.l) (j : ℕ) (h : j ≠ w.l-1) :
    w.down.rowSpace o j = w.rowSpace o j := by
  by_cases a : j < w.l
  · rw [rowSpace,rowSpace,ite_eq_left a,ite_eq_left (show j < w.down.l by
      simp only [down];omega)]
  have l (u : ℕ) : u+1-(j-(w.l-1)) = u-(j-w.l) := by omega
  simp only [rowSpace,down,ite_eq_right a,ite_eq_right (show ¬ j < w.l-1 by omega),
    divisor,deg,l]

end Orders

def orders : Orders := ⟨o.v.l,o.v.p,o.v.q,o.v.r⟩

end Cluster

end
end EPI.Quartet
