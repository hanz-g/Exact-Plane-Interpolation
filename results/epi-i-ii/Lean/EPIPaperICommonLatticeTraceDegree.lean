import EPIPaperICommonPointed

/-! Read the class and degree of the scheme-theoretic trace of the other equation, with multiplicities included. -/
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
variable {G : Realized K (strict v B)} [IsIntegral C.ideal.subscheme]

theorem trace_cartier [SmoothOfRelativeDimension 1 (C.ideal.subscheme ↘ Spec (.of K))]
    (u : Lift.MeetsAway C G) : (traceIdeal C G.ideal).IsEffectiveCartier := by
  have := Disk.curve_proper C
  obtain ⟨_,t,_,_,z,x⟩ := u
  obtain ⟨s,k,h⟩ := SectionCurve.trace_section ((sup_comm _ _).trans x)
  change (G.ideal.comap C.ideal.subschemeι).IsEffectiveCartier
  rw [h]
  apply point_cartier (K:=K)
  change s ≫ C.ideal.subschemeι ≫ down (coordinates v) ≫ ProjectiveMarks.base K = _
  rw [← Category.assoc,k,← Category.assoc,z,ProjectiveMarks.to_base]

include i in
theorem trace_degree (h : (traceIdeal C G.ideal).IsEffectiveCartier)
    (p : Nonnegative A) (q : Nonnegative B) :
    h.toInvertibleSheaf.eulerDegree K = - pair A B := by
  have k : mk G.cartier.toInvertibleSheaf = signed i (-B) := by
    rw [signed_neg,signed_of_nonneg i q,← equation_class i G,SectionCurve.divisor]
    exact (inv_inv _).symm
  have f := G.cartier.pullback_mk_toInvertibleSheaf (g:=C.ideal.subschemeι) h
  rw [LineBundleClass.pullback_mk] at f
  have t : h.toInvertibleSheaf.eulerDegree K =
      (onCurve C G.cartier.toInvertibleSheaf).eulerDegree K :=
    congrArg (LineBundleClass.eulerDegree K) f.symm
  have v₀ := restrict_degree i C G.cartier.toInvertibleSheaf
  exact t.trans <| v₀.trans <| (congrArg₂ (classIntersectionNumber K (general v))
    (signed_of_nonneg i p).symm k).trans <| (signed_intersection i A (-B)).trans (neg_pair A B)

end
end EPI.Incidence.Coble.TwoWeights.Lattice
