import EPIPaperICommonGermComparisonTests

/-! Extend the lattice Euler polynomial to all integer coordinates by differences, including negative multiplicities. -/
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

theorem signed_twice (D : Div) : 2*euler D = Coble.norm D - Kdot D + 2 := by
  have v : D + D⁻ = D⁺ := eq_sub_iff_add_eq.mp (parts D).symm
  have h := twice_euler (positive D)
  have w := twice_euler (negative D)
  have y := congrArg (fun a => Coble.norm a - Kdot a + 2) v
  rw [norm_add,Kdot,pair_add] at y
  unfold euler Kdot at *
  omega

theorem signed_euler_add (A B : Div) :
    euler (A+B) = euler A + euler B - 1 + pair A B := by
  have e := signed_twice (A+B)
  rw [norm_add,Kdot,pair_add] at e
  have e₁ := signed_twice A
  have e₂ := signed_twice B
  unfold Kdot at e₁ e₂
  omega

theorem zero_euler : euler 0 = 1 := by
  have k := signed_twice 0
  simp [norm_formula,k_formula] at k
  omega

end
end EPI.Incidence.Coble.TwoWeights.Lattice
