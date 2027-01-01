import EPIPaperICommonGermLocalParameter

/-! An affine equation read on the branch is a uniformizer on the marked curve. -/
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

open EPIPaperI.CriticalProjectiveX0WeightFrame
open Lift (face test_value)


theorem AtTrace.from_plane (d : Z ⟶ ProjectiveMarks.Plane K)
    (φ : Bin K →+* PowerSeries K) (e : T.g ≫ d = affineTest φ)
    (k : φ f = PowerSeries.X) : T.HasParameter := by
  let y := Spec.map (CommRingCat.ofHom φ)
  have u : ⊤ ≤ affineTest φ ⁻¹ᵁ face K 0 := fun p _ =>
    top_le_xZeroParameterization_preimage K (show y p ∈ ⊤ from trivial)
  have w : ⊤ ≤ (T.g ≫ d) ⁻¹ᵁ face K 0 := by rw [e]; exact u
  let O := d ⁻¹ᵁ face K 0
  have h : T.g (closedPoint (PowerSeries K)) ∈ O :=
    w (show closedPoint (PowerSeries K) ∈ (⊤ : (SpecOf (PowerSeries K)).Opens) from trivial)
  let x := atOpen d (show O ≤ d ⁻¹ᵁ face K 0 from le_rfl) (planeRing K f)
  refine ⟨O,h,x,?_⟩
  have a : atOpen T.g (T.full h) x =
      (Scheme.ΓSpecIso (.of (PowerSeries K))).inv (φ f) :=
    (at_comp T.g d (T.full h) le_rfl w (planeRing K f)).trans
      ((at_same e w u _).trans (test_value φ u f))
  exact (congrArg (fun r => (Scheme.ΓSpecIso (.of (PowerSeries K))).hom r) a).trans
    ((ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (PowerSeries K))).inv_hom_id _).trans k)

end
end EPI.Incidence.Coble.TwoWeights.Branch
