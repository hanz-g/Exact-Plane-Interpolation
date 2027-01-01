import EPIEllipticNineProduct

/-! Cancel a common multiplicity at all nine nodes over the exact field of definition. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

abbrev Fld := ↥FieldOfDefinition

def w : Fld := periodOf modelPoint
def nodeWeight (i : Fin 9) : Fld :=
  2 / (contact modelPoint (node i).1 * contact modelPoint (node i).2)
def traceParam := w^2 + (w⁻¹)^2

theorem w_ne : w ≠ 0 :=
  div_ne_zero (opens (RingHom.id FieldOfDefinition)).base (by norm_num : (8:Fld) ≠ 0)

theorem nodeWeight_ne (i : Fin 9) : nodeWeight i ≠ 0 := by
  have h := (opens (RingHom.id FieldOfDefinition)).nonzero
  exact div_ne_zero (by norm_num : (2:Fld) ≠ 0) (mul_ne_zero (h _) (h _))

theorem nodeWeight_prod : ∏ i, nodeWeight i = w ^ (-3:ℤ) := by
  unfold nodeWeight
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,← pairs,product_at_model,
    w,periodOf,zpow_neg,zpow_ofNat,div_pow,inv_div]
  norm_num

def multiplier (d k x n : ℤ) (m : Fin 9 → ℤ) : Fld :=
  w ^ (d-6*k+x-2*n) * ∏ i, nodeWeight i ^ (m i-2*k-x)

theorem cancel_common (d k x n M : ℤ) (m : Fin 9 → ℤ) :
    multiplier d k x n m = w ^ (d+4*x-3*M-2*n) * ∏ i, nodeWeight i ^ (m i-M) := by
  let t := M-2*k-x
  have h (i) : nodeWeight i ^ (m i-2*k-x) = nodeWeight i ^ (m i-M) * nodeWeight i ^ t := by
    rw [← zpow_add₀ (nodeWeight_ne i)]
    congr 1
    dsimp [t]
    ring
  unfold multiplier
  simp_rw [h]
  rw [prod_mul_distrib,prod_zpow,nodeWeight_prod,← zpow_mul,
    mul_comm (∏ i, nodeWeight i ^ (m i-M)),← mul_assoc,← zpow_add₀ w_ne]
  congr 2
  dsimp [t]
  ring

end
end EPI.Elliptic
