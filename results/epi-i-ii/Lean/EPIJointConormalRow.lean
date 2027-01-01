import EPIPaperISimultaneousFamily

/-! Use the actual conormal sequences of each direction in stating
the prescribed-class theorem. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] {M N : X.Modules}
variable (C : Realized K M) (B : Realized K N)


open EPI.ExtRow EPI.ExtRow.Thickening EPI.ActualNormalConnecting.Realized
variable {v : Ten → K × K} {f s : Bin K}

variable {Y : Scheme.{u}} {i : X ⟶ Y}
  (d : Motion K → Direction i) (P : LiftedLine d M) (Q : LiftedLine d N)

def ActualRows (C : Realized K M) (d : Motion K → Direction i)
    (P : LiftedLine d M) : Prop :=
  ∀ w, ∃ (a : unitLine C.ideal.subscheme ⟶ C.inFamily (d w).j)
      (b : C.inFamily (d w).j ⟶ conormal C.ideal) (z : a ≫ b = 0)
      (r : (ShortComplex.mk a b z).ShortExact),
      familyClass d P C w = C.cls ⟨_,a,b,z,r⟩ ∧
      (∀ R : C.rows, (∃! u, (show C.rows from ⟨_,a,b,z,r⟩).Fixed R u) ↔
        familyClass d P C w = C.cls R) ∧
      ((∃! l : conormal C.ideal ⟶ C.inFamily (d w).j, l ≫ b = 𝟙 _) ↔ extendsIn d P C w)

def Joint (v : Ten → K × K) (f s : Bin K)
    (d : Motion K → Direction i) (P : LiftedLine d M) (Q : LiftedLine d N) : Prop :=
  let _ := overClosed K C.ideal
  let _ := overClosed K B.ideal
  ActualRows C d P ∧ ActualRows B d Q ∧
  ∃! e : (C.group ≃ₗ[K] Coker v fast) × (B.group ≃ₗ[K] Coker v slow),
    (∀ w, e.1 (familyClass d P C w) = differential v fast f w) ∧
    (∀ w, e.2 (familyClass d Q B w) = differential v slow s w) ∧
    Prescribes C B v f s (familyClass d P C) (familyClass d Q B) e.1 e.2

theorem rows [IsIntegral X] [∀ w, IsClosedImmersion (d w).j] : ActualRows C d P :=
  family_row d P C

def Controls (v : Ten → K × K) (f s : Bin K) : Prop :=
  let _ := overClosed K C.ideal
  let _ := overClosed K B.ideal
  ∃ (x : LocalData K →ₗ[K] C.group) (y : LocalData K →ₗ[K] B.group),
    Directions v f s x y

theorem joint_of [IsIntegral X] [IsClosedImmersion i] [∀ w, IsClosedImmersion (d w).j]
    {ι : Type u} {q : ι → Γ(Y,⊤)} (t : ι → Motion K →ₗ[K] K)
    (gen : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range q)))
    (ev : ∀ z, (d z).Evaluates q t z)
    (liftF : ∀ w, extendsIn d P C w → Normal.Lift v fast f w)
    (liftS : ∀ w, extendsIn d Q B w → Normal.Lift v slow s w)
    (h : Controls C B v f s) : Joint C B v f s d P Q := by
  let _ := overClosed K C.ideal
  let _ := overClosed K B.ideal
  obtain ⟨x,y,r⟩ := h
  exact ⟨rows C d P,rows B d Q,prescribe_family C B t gen d ev P Q liftF liftS x y r⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
