import EPI.SeamSplitMove

/-! The radial coordinate change extends the labeled center to the punctured exceptional charts. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A : Type*} [Field K] [CommRing A]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

variable {D' : Expansion K 11} {E' : Expansion K 1} {z' ν' : Fin 2 → K} {x' y' a b : K}

variable {N : Frame K} {j : Fin 11}

open MvPolynomial

open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ValuedArc Image FastCurve
variable {w : Fin 2 → PowerSeries K} {p : K × K} {i : Fin 2} {m n : ℕ} {g : Plane K}

theorem radial_residue (z : Fin 2 → K) (r : PowerSeries.constantCoeff ∘ w = markCoordinate p)
    (i : Fin 2) : (residue z).comp (radial w i) = residue (source p i z) := by
  apply RingHom.ext
  intro F
  rw [RingHom.comp_apply,CenterMeet.residue,RingHom.comp_apply,radial_field _ r,polar_value]
  rfl

theorem radial_model (t : RadialPair D' D E' E w i n m g)
    (r : PowerSeries.constantCoeff ∘ w = markCoordinate p)
    (h : eval z (residualBase D) = 0) : eval (source p i z) (residualBase D') = 0 := by
  rw [← polar_value,SeamAffine.radial_center r t.fast,map_mul,h,mul_zero]

theorem radial_located (t : RadialPair D' D E' E w i n m g)
    (r : PowerSeries.constantCoeff ∘ w = markCoordinate p)
    (l : Located e D' E' (source p i z) ν)
    (u : z 0 ≠ 0) (k : eval z (residualBase D) = 0) (b : E.base = D.base) :
    Located e D E z ν := by
  have s : IsUnit (residue z (X 0)) := by
    rw [CenterMeet.residue,RingHom.comp_apply,map_X,eval_X]
    exact isUnit_iff_ne_zero.mpr u
  have h := LabelFrame.on_ray t s
  rw [radial_residue z r] at h
  exact moved h l k b
end
end EPI.Incidence.Coble.SplitSections
