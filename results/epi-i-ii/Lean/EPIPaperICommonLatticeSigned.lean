import EPIPaperICommonLatticeIntersection

/-! Extend the marked line bundle to all signed lattice classes. The quotient is independent of the presentation as a difference. -/
namespace EPI.Incidence.Coble.TwoWeights.Lattice
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal Cusp
variable {A B D : Div}

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
open BlowBase
open EPI.Incidence.Coble.SectionCurve (total Oplus strictClass)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_toInvertibleSheaf_mul)
open TauCeti.AlgebraicGeometry.Chow
attribute [local instance] MvPolynomial.gradedAlgebra

def signed (A : Div) : LineBundleClass (general v) :=
  strictClass i A⁺ / strictClass i A⁻

theorem positive (A : Div) : Nonnegative A⁺ := posPart_nonneg A

theorem negative (A : Div) : Nonnegative A⁻ := negPart_nonneg A

theorem parts (A : Div) : A⁺ - A⁻ = A :=
  Prod.ext (posPart_sub_negPart A.1) (funext fun j => posPart_sub_negPart (A.2 j))

theorem presented (p : Nonnegative A) (q : Nonnegative B) (w : D = A-B) :
    signed i D = strictClass i A / strictClass i B := by
  have t := sub_eq_sub_iff_add_eq_add.mp ((parts D).trans w)
  unfold signed
  rw [div_eq_div_iff_mul_eq_mul,← strict_add i (positive D) q,← strict_add i p (negative D),t]

theorem signed_add (A B : Div) : signed i (A+B) = signed i A * signed i B := by
  rw [presented i ((positive A).add (positive B)) ((negative A).add (negative B))
    (by rw [add_sub_add_comm,parts,parts]),
    strict_add i (positive A) (positive B),strict_add i (negative A) (negative B),
    ← div_mul_div_comm]
  rfl

theorem signed_zero : signed i 0 = 1 := by simp [signed]

theorem signed_neg (A : Div) : signed i (-A) = (signed i A)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← signed_add,neg_add_cancel,signed_zero]

theorem strict_zero : strictClass i 0 = 1 := by
  have m := strict_add (A:=0) (B:=0) i ⟨le_rfl,fun _ => le_rfl⟩ ⟨le_rfl,fun _ => le_rfl⟩
  rw [zero_add] at m
  exact mul_left_cancel (m.symm.trans (mul_one _).symm)

theorem signed_of_nonneg (p : Nonnegative A) : signed i A = strictClass i A := by
  rw [presented i p (B:=0) ⟨le_rfl,fun _ => le_rfl⟩ (sub_zero A).symm,strict_zero,div_one]

end
end EPI.Incidence.Coble.TwoWeights.Lattice
