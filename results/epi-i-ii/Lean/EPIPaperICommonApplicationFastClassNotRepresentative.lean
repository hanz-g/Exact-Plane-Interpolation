import EPIPaperICommonApplicationJoinedMapOnFast

/-! The condition depends only on the actual cohomology class. No auxiliary representative is an input -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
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
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}


theorem MarkedRows.fast_class_iff
    (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))
    (n : ¬ f ∣ s) (ha : 0 < P.a.toNat) :
    (∃ x : A.C.group, Function.Injective (A.fastMatrix x D P z U)) ↔
    ∃ R : A.C.rows, A.fastPrevious R D P z = 0 ∧ Disjoint U (A.fastTopImage R D P z) := by
  constructor
  · rintro ⟨x,k⟩
    refine ⟨A.C.representative x,(A.fast_matrix_iff _ U n ha).mp ?_⟩
    rwa [A.C.cls_rep]
  rintro ⟨R,d⟩
  exact ⟨_,(A.fast_matrix_iff R U n ha).mpr d⟩

theorem MarkedRows.small_fast_iff (N : A.G.rows) (n : ¬ f ∣ s) (ha : 0 < P.a.toNat) :
    A.smallFastTest N D P z ↔
    let L := A.survivingOnFast N D P z
    ∃ U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)), U ≤ L ∧
      (finrank K U:ℤ) = min (finrank K L:ℤ) (fastNeed D P z) ∧
      ∃ x : A.C.group, Function.Injective (A.fastMatrix x D P z U) := by
  simp only [MarkedRows.smallFastTest,A.fast_class_iff _ n ha]

end
end EPI.Incidence.Coble.TwoWeights.Applications
