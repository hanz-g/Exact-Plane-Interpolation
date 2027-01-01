import EPIPaperICommonLatticeIsometry

/-! The class of a realized equation, and the degree of an arbitrary line restricted to its integral zero scheme. -/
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

theorem equation_class (C : Realized K (strict v A)) :
    SectionCurve.divisor C.cartier = strictClass i A := by
  have := integral (separate i)
  let L := bundle _ C.frames
  let t : Γ(L.obj,⊤) := C.section₀
  have nz : t ≠ 0 := C.nz
  have m : mk C.cartier.toInvertibleSheaf = (mk L)⁻¹ :=
    L.mk_toInvertibleSheaf_zeroIdealSheaf nz
  exact (congrArg Inv.inv m).trans ((inv_inv _).trans (SectionCurve.strict_class i A C))

theorem restrict_degree (C : Realized K (strict v A)) [IsIntegral C.ideal.subscheme]
    (L : InvertibleSheaf (Surface (coordinates v))) :
    (onCurve C L).eulerDegree K =
      classIntersectionNumber K (general v) (strictClass i A) (mk L) := by
  let x := coordinates v
  have : (Surface x).IsProjectiveOver K := projective x
  have dim := C.cartier.topologicalKrullDim_subscheme_le (d:=1) (dimension (separate i)).le
  have w := classIntersectionNumber_inv_mk_toInvertibleSheaf K C.ideal C.cartier dim (mk L)
  rw [LineBundleClass.intersectionNumber_def,LineBundleClass.pullback_mk,
    LineBundleClass.eulerDegree_mk] at w
  exact w.symm.trans (congrArg (fun a => classIntersectionNumber K (general v) a (mk L))
    (equation_class i C))

end
end EPI.Incidence.Coble.TwoWeights.Lattice
