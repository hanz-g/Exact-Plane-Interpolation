import EPIPaperICommonLatticeDegree

/-! Degree of the actual conormal line computed without a choice of basis for the normal cohomology. -/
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
open BinaryFrame
attribute [local instance] overClosed
variable {C : Realized K (strict v A)}

include i in
theorem conormal (C : Realized K (strict v A)) [IsIntegral C.ideal.subscheme]
    (p : Nonnegative A) :
    (conormalBundle C.cartier).eulerDegree K = - Coble.norm A := by
  have k : mk C.cartier.toInvertibleSheaf = signed i (-A) := by
    rw [signed_neg,signed_of_nonneg i p,← equation_class i C,SectionCurve.divisor]
    exact (inv_inv _).symm
  have h := restrict_degree i C C.cartier.toInvertibleSheaf
  exact h.trans <| (congrArg₂ (classIntersectionNumber K (general v)) (signed_of_nonneg i p).symm k).trans <|
    (signed_intersection i A (-A)).trans (neg_pair A A)

theorem nonneg_system (m n d : ℕ) : Nonnegative (systemClass d m n) :=
  ⟨Int.natCast_nonneg _, fun j => by simp only [systemClass];split <;> omega⟩

theorem fast_nonneg : Nonnegative fast := nonneg_system _ _ _

theorem slow_nonneg : Nonnegative slow := nonneg_system _ _ _

end
end EPI.Incidence.Coble.TwoWeights.Lattice
