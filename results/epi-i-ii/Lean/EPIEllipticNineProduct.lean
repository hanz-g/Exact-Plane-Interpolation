import EPIExpandingAbsoluteValue
import EPI.CuspNormalTest
import EPI.NormalArcNine
import EPI.PlaneBlowupResolve

/-! The product of the nine node pairs from a single cubic through them. No dualizing-differential calculation. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPIOneMarkedRees EPI.PolynomialJet

theorem cubic_product [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    pairs (point e) = (point e 0)^3 := by
  obtain ⟨f,a,_⟩ := nine_primitive.equation (sample_bound e) (sites_injective e)
  have g : f ∈ sections (site (point e)) (systemClass 3 0 1) :=
    mem_sections.mpr ⟨by change _ ≤ nine.1.toNat; rw [← a.degree]; omega,fun j => (a.order j).1⟩
  have y : MvPolynomial.eval (0 : Fin 2 → K) f ≠ 0 := by
    intro z
    have d := (a.order 0).2
    rw [first_site] at d
    apply d
    apply Coble.mem_one.mpr
    rw [show markCoordinate ((0,0):K × K) = 0 by funext i; fin_cases i <;> rfl,z]
  have b := exhausted e g (by decide)
  rw [Nat.sub_zero,pow_one,atStart,atEnd,PlaneBlowup.zero_value,PlaneBlowup.zero_value] at b
  exact mul_right_cancel₀ y b.symm

theorem product_at_model : pairs modelPoint = (modelPoint 0)^3 := by
  let e := Marked.embed ℂ
  apply e.injective
  rw [map_pow,show e (pairs modelPoint) = pairs (point e) by
    simp only [pairs,contact,map_prod,map_mul]; rfl,cubic_product e]
  rfl

theorem model_expands :
    ∃ v : AbsoluteValue FieldOfDefinition ℝ, 1 < v (periodOf modelPoint) := by
  have nz : modelPoint 0 ≠ 0 := (opens (RingHom.id FieldOfDefinition)).base
  exact expanding (div_ne_zero nz (by norm_num : (8:FieldOfDefinition) ≠ 0))
    (period_order (RingHom.id _))

end
end EPI.Elliptic
