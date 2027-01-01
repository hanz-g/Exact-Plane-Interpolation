import EPIPaperICommonGermEvaluation

/-! Scalar extension of the local expansion at the marked intersection. -/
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
  (T : AtTrace (K:=K) I S) {U : Z.Opens} (h : T.g (closedPoint (PowerSeries S)) ∈ U)


attribute [local instance] BinaryFrame.openAlgebra

include h in
theorem AtTrace.constant (x : K) :
    T.read h (algebraMap K Γ(Z,U) x) = algebraMap K (PowerSeries S) x := by
  change (Scheme.ΓSpecIso (.of (PowerSeries S))).hom
    (atOpen T.g (T.full h) (BinaryFrame.baseMap U.leTop (baseRingToGlobalSections K Z x))) = _
  rw [cut_before T.g (T.full h) _ le_top]
  have e : T.g.appTop (baseRingToGlobalSections K Z x) =
      (Scheme.ΓSpecIso (.of (PowerSeries S))).inv (algebraMap K (PowerSeries S) x) := by
    rw [baseRingToGlobalSections_apply,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,T.base]
    exact ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K (PowerSeries S)))).symm x
  exact (congrArg (fun y => (Scheme.ΓSpecIso (.of (PowerSeries S))).hom y)
    ((ConcreteCategory.congr_hom T.g.appLE_eq_app _).trans e)).trans
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (PowerSeries S))).inv_hom_id _)

def AtTrace.taylor (h : T.g (closedPoint (PowerSeries S)) ∈ U) :
    Γ(Z,U) →ₐ[K] PowerSeries S where
  toRingHom := T.read h
  commutes' := T.constant h

end
end EPI.Incidence.Coble.TwoWeights.Branch
