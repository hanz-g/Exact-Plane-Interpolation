import EPIJointConormalRow
import EPIMarkedNormalRank

/-! The initial isomorphisms need only exist. No basis on the normal
groups or choice of scalar in either central equation enters the result. -/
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


open Hartogs
attribute [local instance] Hartogs.over
variable {v : Ten → K × K} {f s : Bin K}

def AllFrames (v : Ten → K × K) (f s : Bin K) : Prop :=
  ∀ {U V : Type u} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (g : U ≃ₗ[K] Coker v fast) (l : V ≃ₗ[K] Coker v slow),
    Directions v f s (g.symm.toLinearMap.comp (obstruction v fast))
      (l.symm.toLinearMap.comp (obstruction v slow))

theorem control (e : Function.Injective v) (h : AllFrames v f s)
    (C : Realized K (strict v fast)) (B : Realized K (strict v slow)) :
    Controls C B v f s := by
  let _ := overClosed K C.ideal
  let _ := overClosed K B.ideal
  obtain ⟨g⟩ := normal_coker e fast C
  obtain ⟨l⟩ := normal_coker e slow B
  exact ⟨_,_,h g l⟩

theorem all_frames {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}
    (h : LocalModel e v f s P Z) : AllFrames v f s := by
  intro U V _ _ _ _ g l
  exact directions_on h g l (fun z => g.apply_symm_apply _) (fun z => l.apply_symm_apply _)

end
end EPI.Incidence.Coble.SmoothingWithArcs
