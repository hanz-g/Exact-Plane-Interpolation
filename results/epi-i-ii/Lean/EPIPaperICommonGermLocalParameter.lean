import EPIPaperICommonGermExactRectangle

/-! A local parameter detected in the formal point on one neighbourhood persists on all smaller neighbourhoods. -/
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
open IsLocalRing
variable {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {I : Z.IdealSheafData}
  (T : AtTrace (K:=K) I K) {U : Z.Opens}
attribute [local instance] BinaryFrame.openAlgebra


def AtTrace.HasParameter : Prop :=
  ∃ (U : Z.Opens) (h : T.g (closedPoint (PowerSeries K)) ∈ U) (x : Γ(Z,U)),
    T.taylor h x = PowerSeries.X

theorem AtTrace.centre_mem : T.g (closedPoint (PowerSeries K)) ∈ I.support := by
  apply support_antitone T.onTrace
  change _ ∈ (((centre K ≫ T.g).ker).support : Set Z)
  rw [Scheme.Hom.support_ker]
  exact subset_closure ⟨closedPoint K,congrArg T.g (centre_image (S:=K))⟩

theorem AtTrace.support [IsSeparated (Z ↘ Spec (.of K))] (p : RationalSection K I)
    (h : T.g (closedPoint (PowerSeries K)) ∈ U) : (I.support : Set Z) ⊆ U := by
  have := p.x.isClosedImmersion_of_comp_eq_id p.base
  have k := T.centre_mem
  have a : (I.support : Set Z) = Set.range p.x := by
    refine (congrArg (fun J : Z.IdealSheafData => (J.support : Set Z)) p.cut).trans ?_
    rw [Scheme.Hom.support_ker,p.x.isClosedEmbedding.isClosed_range.closure_eq]
  change _ ∈ (I.support : Set Z) at k
  rw [a] at k
  obtain ⟨w,e⟩ := k
  exact p.contains (w:=w) (e.symm ▸ h)

theorem AtTrace.shrink (h : T.g (closedPoint (PowerSeries K)) ∈ U)
    {O : Z.Opens} (i : U ≤ O) (p : T.g (closedPoint (PowerSeries K)) ∈ O) (x : Γ(Z,O)) :
    T.taylor h (Z.presheaf.map (homOfLE i).op x) = T.taylor p x :=
  congrArg (Scheme.ΓSpecIso (.of (PowerSeries K))).hom
    (cut_before T.g (T.full h) (homOfLE i) (T.full p) x)

end
end EPI.Incidence.Coble.TwoWeights.Branch
