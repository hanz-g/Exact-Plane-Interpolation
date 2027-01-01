import EPIPaperIBlowupCompare

/-! The two local modified curve rings are the two standard charts of the blow-up of the original curve along (J,t). -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
variable {K : Type*} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type*} [CommRing A] [CommRing B] {x y : A}

def baseCentre (S : Expansion K m) : Ideal (Plane K) := pairIdeal S.base (stepOnPlane K)

def curveCentre (S : Expansion K m) : Ideal (Hyp (whole S)) :=
  (baseCentre S).map (hypMap (whole S))

theorem turn (S : Expansion K m) (i : Face) :
    pairIdeal (scale i S) (other i S) = baseCentre S := by
  cases i
  · rfl
  unfold baseCentre pairIdeal
  rw [Set.pair_comm]
  rfl

theorem on_curve_centre (S : Expansion K m) (i : Face) :
    pairIdeal (hypMap (whole S) (scale i S)) (hypMap (whole S) (other i S)) = curveCentre S := by
  rw [curveCentre,← turn S i,pairIdeal,pairIdeal,Ideal.map_span,Set.image_insert_eq,
    Set.image_singleton]

abbrev CurveChart (S : Expansion K m) (i : Face) :=
  Native (curveCentre S) (hypMap (whole S) (scale i S))

abbrev curvePull (S : Expansion K m) (i : Face) : Plane K →+* CurveChart S i :=
  (coeff (curveCentre S) (hypMap (whole S) (scale i S))).comp (hypMap (whole S))

theorem curve_native (a : Entire S) (i : Face) :
    ∃ E : Curve S i ≃+* CurveChart S i, ∀ b, E (over S i b) = curvePull S i b :=
  comparison (on_curve_centre S i) (on_curve a i) (fun _ _ _ h y g => curve_regular h y g)

end
end EPI.Incidence.Coble.ModifiedChart
