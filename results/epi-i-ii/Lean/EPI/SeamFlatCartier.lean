import EPI.SeamFlatDomain

/-! Non-zero-divisors on both flat ambient charts, with the full exceptional factors in their coordinate rings. -/
namespace EPI.Incidence.Coble.SeamFlat
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

variable {d₀ : Bin K} {i : Face}

theorem original_ne (l : residualBase S ≠ 0) (w : residualRows S 0 ≠ 0) :
    whole S ≠ 0 := by
  intro p
  have t := CenterMeet.reduction S
  rw [p,map_zero] at t
  exact mul_ne_zero w (pow_ne_zero _ l) t.symm

theorem surface_factor (S : Expansion K m) (i : Face) :
    onFace i S (C (whole S)) =
      onFace i S (C (scale i S)) ^ m * onFace i S (divisor i S) :=
  by
    have t := whole_factor (K:=K) (S:=S) (i:=i) (A:=Surface i S) (ρ:=onFace i S) (onFace_zero i S)
    exact t

theorem cartier (l : residualBase S ≠ 0) (w : residualRows S 0 ≠ 0) (i : Face) :
    IsRegular (onFace i S (divisor i S)) := by
  have : IsDomain (Surface i S) := surface_domain l i
  refine IsRegular.of_ne_zero (R:=Surface i S) ?_
  intro b
  have t := surface_factor S i
  rw [b,mul_zero] at t
  exact original_ne l w ((plane_injective l i) (t.trans (map_zero _).symm))

theorem surface_flat (l : residualBase S ≠ 0) (i : Face) :
    Module.Flat (PowerSeries K) (Surface i S) := by
  have : IsDomain (Surface i S) := surface_domain l i
  refine flat_of_parameter (K:=K) (R:=Surface i S) ?_
  intro y h
  apply (mul_eq_zero.mp h).resolve_left
  intro w
  have b : onFace i S (C (stepOnPlane K)) = 0 := w
  exact step_on_plane_ne K ((plane_injective l i) (b.trans (map_zero _).symm))
end
end EPI.Incidence.Coble.SeamFlat
