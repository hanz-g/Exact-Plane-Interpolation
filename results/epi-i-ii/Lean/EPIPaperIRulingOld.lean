import EPIPaperIRulingLocalRing

/-! The old surface in the two charts is cut out by the right homogeneous coordinate, by cancellation of the exceptional divisor. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.ModifiedChart
open EPI.Incidence.Coble.BridgeProduct
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.LabelFrame
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees
open Polynomial
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type u} [CommRing A] [CommRing B] {x y z : A}
variable {ρ : Plane K →+* A}

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec contract Rees)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.PlaneBase (ofRing)

variable {U Y : Scheme.{u}} {J D : U.IdealSheafData}
variable {p : Y ⟶ U} {q : Y ⟶ SpecOf (Plane K)}
variable {r : Roof J (baseCentre S) p q} {C : Charts S}
variable {w : SpecOf A ⟶ Y} {P : SpecOf A ⟶ J.blowup}

open EPI.Incidence.Coble.Hypersurface (principal)
variable {O : J.blowup.IdealSheafData}

def verticalRatio (S : Expansion K m) (i : Face) : Surface i S :=
  rightCoord i (onFace i S X)

theorem time_factor (S : Expansion K m) (i : Face) :
    onSurface S i (stepOnPlane K) = rad S i * verticalRatio S i := by
  cases i
  · exact (reads (S:=S) (i:=.old) (A:=Surface .old S) (RingHom.id (Surface .old S))).symm
  exact (mul_one (onSurface S .bridge (stepOnPlane K))).symm

theorem old_on_chart [IsOpenImmersion p] (r : Roof J (baseCentre S) p q) (f : Square S i)
    (a : Entire S) (u : J.comap p = (sheaf (baseCentre S)).comap q)
    (d : D.comap p = (principal (stepOnPlane K)).comap q)
    (w : O * ModifiedChart.exceptional J = D.comap J.blowupToBase) :
    O.comap (toModification r f) = (principal (verticalRatio S i)).comap (toFace r f) := by
  have j : (ModifiedChart.exceptional J).comap (toModification r f) = (principal (rad S i)).comap (toFace r f) := by
    rw [ModifiedChart.exceptional,← comap_comp,toModification_over,comap_comp J]
    have e : (sheaf (baseCentre S)).comap (faceMap S i) = principal (rad S i) :=
      centre_principal a i
    rw [← e,← comap_comp (sheaf _),toFace_over,comap_comp (sheaf _)]
    exact congrArg (fun M : Y.IdealSheafData => M.comap (toOriginal r f)) u
  have h : ((ModifiedChart.exceptional J).comap (toModification r f)).IsEffectiveCartier :=
    J.isEffectiveCartier_comap_blowupToBase.comap _
  apply h.mul_left_cancel
  have z : (principal (stepOnPlane K)).comap (faceMap S i) =
      principal (rad S i * verticalRatio S i) := by
    rw [faceMap,PlaneBase.ofRing,Hypersurface.pull,time_factor]
  rw [← comap_mul,mul_comm,w,j,← comap_mul,← ExceptionalWeight.product,← z,
    ← comap_comp (principal _),toFace_over,← comap_comp D,toModification_over,
    comap_comp D,d,← comap_comp (principal _)]

end
end EPI.Incidence.Coble.RulingPoint
