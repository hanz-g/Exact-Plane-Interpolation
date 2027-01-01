import EPIPaperICommonApplicationNonzeroSignedRestriction
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree

/-! On an integral Cartier curve, a degree-zero restriction with a strict section jump is trivial. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

variable [X.IsProjectiveOver K] {A B : LineBundleClass X}
  {I : X.IdealSheafData}
open EPI.Incidence.Coble.GeometricNef

theorem trivial_restriction_of_jump [IsIntegral I.subscheme] (c : I.IsEffectiveCartier)
    (d : topologicalKrullDim X ≤ 2)
    (l : classIntersectionNumber K X (GeometricNef.divisor c) B = 0)
    (h : betti K (B * mk c.toInvertibleSheaf) 0 < betti K B 0) :
    LineBundleClass.pullback I.subschemeι B = 1 := by
  let _ := overClosed K I
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  have b := c.topologicalKrullDim_subscheme_le (d:=1) d
  have : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of K)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field _).mpr b
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial I.subscheme).obj 0
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial I.subscheme).obj 1
  have t : 0 < betti K (LineBundleClass.pullback I.subschemeι B) 0 := restriction_of_jump K c h
  rw [GeometricNef.divisor,classIntersectionNumber_inv_mk_toInvertibleSheaf K I c b,
    LineBundleClass.intersectionNumber_def] at l
  obtain ⟨L,r⟩ := mk_surjective (LineBundleClass.pullback I.subschemeι B)
  rw [← r,betti_zero] at t
  rw [← r,LineBundleClass.eulerDegree_mk] at l
  have := Module.nontrivial_of_finrank_pos t
  obtain ⟨s,n⟩ := exists_ne (0 : Γ(L.obj,⊤))
  exact r.symm.trans ((InvertibleSheaf.eulerDegree_eq_zero_iff_of_ne_zero K L s n).mp l)

end
end EPI.Incidence.Coble.TwoWeights.Applications
