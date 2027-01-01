import EPI.SeamNewtonAxes

/-! All eleven affine roots on the chosen line come from the marked parameters by one affine change. -/
namespace EPI.Incidence.Coble.NewtonFrame
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame
open Polynomial Bridge
variable {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {f : ι → A} {g : ι → K}
variable {p : Polynomial K} {a b c d : K} {e : FieldOfDefinition →+* K}
variable {m n : ℕ}

variable {h : Fin 11 → K} {F : Polynomial A}

open EPI.Incidence.Coble.FastContacts
variable {x y l r : K} {M : Frame K} {v : Fin (11+1) → K}

variable {k : K}

theorem Axes.hit (w : Axes M x y l r a b k) (e : FieldOfDefinition →+* K)
    (t : K) (i : Fin 11) :
    Hit (point e) M (x-r*t) (y+l*t) i ↔ t = a*parameters (point e) i+b := by
  rw [Hit,← mul_right_inj' w.scale,mul_left_comm k (parameters (point e) i),w.first,w.second,
    show l*(x-r*t)+r*(y+l*t)=l*x+r*y by ring,
    show x*(y+l*t)-y*(x-r*t)=(l*x+r*y)*t by ring]
  conv_rhs => rw [← mul_right_inj' w.complementary]
  constructor
  · intro h
    linear_combination h
  intro h
  linear_combination h

def ReadsFast (e : FieldOfDefinition →+* K) (v : Fin (11+1) → K) (M : Frame K) :=
  ∀ u w, Bridge.atPair u w (Seam.polynomial v) = 0 ↔ ∃ j, Hit (point e) M u w j

theorem Axes.roots (w : Axes M x y l r a b k) (q : ReadsFast e v M) (t : K) :
    (along v x y l r).eval t = 0 ↔ ∃ i, t = a*parameters (point e) i+b := by
  rw [along_eval,q]
  exact exists_congr fun _ => w.hit ..
end
end EPI.Incidence.Coble.NewtonFrame
