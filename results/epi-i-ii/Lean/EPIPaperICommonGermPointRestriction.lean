import EPIPaperICommonGermPointKernel

/-! The marked point has the original ground-field section after passing to the strict transform. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}

open AlgebraicGeometry.Scheme.Modules
open Lift (atOpen at_comp at_same cut_before)
open TopologicalSpace
attribute [local instance] BinaryFrame.openAlgebra
variable {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {I : Z.IdealSheafData} {U : Z.Opens}
variable (P : RationalSection K I)

theorem RationalSection.contains [IsSeparated (Z ↘ Spec (.of K))]
    {w : SpecOf K} (p : P.x w ∈ U) : (I.support : Set Z) ⊆ U := by
  have := P.x.isClosedImmersion_of_comp_eq_id P.base
  have k : (I.support : Set Z) = Set.range P.x :=
    (congrArg (fun J : Z.IdealSheafData => (J.support : Set Z)) P.cut).trans
      (P.x.support_ker.trans P.x.isClosedEmbedding.isClosed_range.closure_eq)
  rw [k]
  rintro _ ⟨y,rfl⟩
  rwa [show y = w from Subsingleton.elim (α:=PrimeSpectrum K) _ _]

variable {C : Realized K (strict v A)} {G : Realized K (strict v B)}

theorem rational_trace (u : Lift.MeetsAway C G) :
    Nonempty (RationalSection K (BinaryFrame.traceIdeal G C.ideal)) := by
  obtain ⟨p,t,_,_,e,q⟩ := u
  obtain ⟨g,a,h⟩ := SectionCurve.trace_section q
  refine ⟨⟨g,?_,h⟩⟩
  change g ≫ G.ideal.subschemeι ≫ down (coordinates v) ≫ ProjectiveMarks.base K = _
  rw [← Category.assoc,a,← Category.assoc,e,ProjectiveMarks.to_base]

end
end EPI.Incidence.Coble.TwoWeights.Branch
