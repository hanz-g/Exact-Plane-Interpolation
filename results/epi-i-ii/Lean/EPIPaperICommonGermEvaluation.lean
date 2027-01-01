import EPIPaperICommonGermFormalPoint

/-! An injective ring homomorphism from any neighbourhood of the intersection point into the parameter ring. -/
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


include h in
theorem AtTrace.full : ⊤ ≤ T.g ⁻¹ᵁ U := (closed_point_mem_iff.mp h).ge

def AtTrace.read (h : T.g (closedPoint (PowerSeries S)) ∈ U) :
    Γ(Z,U) →+* PowerSeries S :=
  (Scheme.ΓSpecIso (.of (PowerSeries S))).hom.hom.comp (atOpen T.g (T.full h))

include h in
theorem AtTrace.injective [QuasiSeparatedSpace Z] :
    Function.Injective (T.read h) := by
  have := T.dense
  apply Function.Injective.comp (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (.of (PowerSeries S))).hom).injective
  have p : T.g ⁻¹ᵁ U = ⊤ := top_unique (T.full h)
  have inj : ∀ (V : (SpecOf (PowerSeries S)).Opens) (e : V = T.g ⁻¹ᵁ U),
      Function.Injective (atOpen T.g e.le) := by
    rintro _ rfl
    unfold atOpen
    rw [Scheme.Hom.appLE_eq_app]
    exact T.g.app_injective U
  exact inj _ p.symm

end
end EPI.Incidence.Coble.TwoWeights.Branch
