import EPIPaperICommonConormalTests

/-! Match actual endpoint diagrams and higher order arcs on the two specified curves of the marked surface. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential

open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPI.PolynomialJet
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}

open EPI.Incidence.Coble.Hartogs EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.PlaneBase EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.TangentBase (Family Reduction)
attribute [local instance] Hartogs.over
variable {R : Type u} [CommRing R]

open EPI.Incidence.Coble.FiberEquation (curve)
open EPI.Incidence.Coble.LocalDisk (LocalModel)
open EPI.Incidence.Coble.SectionCurve (Numerical)
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FastCurve
attribute [local instance 2100] Field.toCommRing

open MarkedSmooth (Charts BothRows obstruction both_rows)

structure HigherTests
    (C : Realized K (Hartogs.strict v fast)) (B : Realized K (Hartogs.strict v slow))
    (F : Family v R) (m : Function.Injective v) (X : Actual v fast f) (G : Actual v slow s) : Prop where
  data : ∃ (A : Reduction F.b F.σ v) (P : ∀ w, TangentBase.Slice F A w)
    (L : LiftedLine (fun w => (P w).model.direction) (Hartogs.strict v fast))
    (Q : LiftedLine (fun w => (P w).model.direction) (Hartogs.strict v slow)),
    let d := fun w => (P w).model.direction
    let _ := overClosed K C.ideal
    let _ := overClosed K B.ideal
    BothRows C B d L Q v f s ∧
    ∃ (g : C.group ≃ₗ[K] Coker v fast) (l : B.group ≃ₗ[K] Coker v slow),
      (∀ w, g (familyClass d L C w) = Transverse.differential v fast f w) ∧
      (∀ w, l (familyClass d Q B w) = Transverse.differential v slow s w) ∧
      ConormalTests C B d L Q g l m X G

theorem higher_tests [PerfectField K] [Infinite K]
    (C : Realized K (Hartogs.strict v fast)) (B : Realized K (Hartogs.strict v slow))
    (F : Family v R) (m : Function.Injective v) (X : Actual v fast f) (G : Actual v slow s)
    (a : Charts v f s) (u : Function.Surjective (jointMap v f s)) (pr : Prime f) (sep : ¬ f ∣ s)
    (h : TangentBase.Matched v f s C B F) : HigherTests C B F m X G := by
  constructor
  obtain ⟨A,P,L,Q,j,_⟩ := h.data
  have : ∀ w, IsClosedImmersion (P w).model.direction.j := fun w => (P w).model.isClosed
  have := CentreCohomology.integral (Hartogs.separate F.distinct)
  let d := fun w => (P w).model.direction
  exact ⟨A,P,L,Q,both_rows C B d L Q (obstruction C B d L Q a u j),
    conormal_tests C B d L Q m X G pr sep j⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
