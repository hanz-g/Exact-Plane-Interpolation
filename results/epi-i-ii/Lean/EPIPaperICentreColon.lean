import EPIPaperICentrePair

/-! One colon finds the centre in a moving chart even when the chosen lift of the sextic is not divisible by the exceptional factor. -/
namespace EPI.Incidence.Coble.ModifiedCentre
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.RadialChart hiding principal
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Smoothing

variable {A : Type u} [CommRing A]

theorem colon_iff {x u h b z : A} (r : Saturation.Cancels x h) :
    z * x ∈ pairIdeal (x * u + b * h) h ↔ z ∈ pairIdeal u h := by
  rw [pairIdeal,mul_comm b,Ideal.span_pair_add_right_mul,pairIdeal,
    Ideal.mem_span_pair,Ideal.mem_span_pair]
  constructor
  · rintro ⟨c,d,l⟩
    have g : h ∣ x * (z - c * u) := by
      refine ⟨d,?_⟩
      calc
        _ = z * x - c * (x * u) := by ring
        _ = h * d := by rw [← l]; ring
    obtain ⟨e,he⟩ := r _ g
    exact ⟨c,e,by rw [mul_comm e,← he];ring⟩
  rintro ⟨c,d,l⟩
  exact ⟨c,d*x,by rw [← l];ring⟩

theorem colon {x u h b Q : A} (r : Saturation.Cancels x h) (l : Q = x * u + b * h) :
    Submodule.colon (pairIdeal Q h) (↑(Ideal.span {x}) : Set A) = pairIdeal u h := by
  ext z
  rw [Ideal.mem_colon_span_singleton,l]
  exact colon_iff r

end
end EPI.Incidence.Coble.ModifiedCentre
