import EPIPaperICommonFinitePrescribed

/-! The classes controlling the finite comparisons are the classes of the actual two families of marked line bundles. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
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


open SmoothingWithArcs CentralJets
attribute [local instance] overClosed

open ArcDifference EPI.Directional ShortContact
open Disk (Readings AllLevels TestedArc)

variable {C : Realized K (Hartogs.strict v fast)} {B : Realized K (Hartogs.strict v slow)}
  {i : Function.Injective v} {X : Actual v fast f} {Y : Actual v slow s}
  {g : C.group ≃ₗ[K] Coker v fast} {l : B.group ≃ₗ[K] Coker v slow}


structure BothInitialForms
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
      ConormalTests C B d L Q g l m X G ∧
      ∃ (E : Readings m C B X s g) (J : Readings m B C G f l), Prescribed E J



theorem Paired.initial [Infinite K] [IsIntegral C.ideal.subscheme] [IsIntegral B.ideal.subscheme]
    {F : Family v R} (h : Paired C B F i X Y) (cop : IsRelPrime f s) :
    BothInitialForms C B F i X Y := by
  obtain ⟨A,P,L,Q,t,g,l,gx,ly,c,r,u⟩ := h.data
  obtain ⟨E⟩ := Disk.fix_readings r
  obtain ⟨J⟩ := Disk.fix_readings u
  exact ⟨A,P,L,Q,t,g,l,gx,ly,c,E,J,prescribe (g:=g) (l:=l) cop _ L Q gx ly c E J⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
