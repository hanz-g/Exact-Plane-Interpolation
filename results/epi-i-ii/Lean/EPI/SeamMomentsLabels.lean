import EPI.SeamMomentsCanonical

/-! Pull both normal root systems along an upper triangular change of the coordinates (J,h). -/
namespace EPI.Incidence.Coble.Moments
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.FastContacts
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} [Fintype ι] {f g : ι → A} {a b : A} {x : Point K}
variable {e : FieldOfDefinition →+* K} {n : ℕ}

variable {p : ι → K} {α β u v r s : K} {M N : Frame K} {j : Fin 11}

variable {P Q P' Q' : K → K → Prop}

structure Labels (x : Point K) (P Q : K → K → Prop) (M : Frame K) : Prop where
  fast : ∀ u v, P u v ↔ ∃ j, Hit x M u v j
  slow : ∀ u v, Q u v ↔ M.left u v = 0

def precompose (M : Frame K) (a b : K) (h : a ≠ 0) : Frame K where
  s := M.s*a
  r := M.s*b+M.r
  q := M.q*a
  t := M.q*b+M.t
  invertible := by
    rw [show M.s*a*(M.q*b+M.t) - (M.s*b+M.r)*(M.q*a) =
        a*(M.s*M.t - M.r*M.q) by ring]
    exact mul_ne_zero h M.invertible

theorem left_pre (M : Frame K) (a b : K) (h : a ≠ 0) (u v : K) :
    (precompose M a b h).left u v = M.left (a*u+b*v) v := by
  simp only [Frame.left,precompose]
  ring

theorem right_pre (M : Frame K) (a b : K) (h : a ≠ 0) (u v : K) :
    (precompose M a b h).right u v = M.right (a*u+b*v) v := by
  simp only [Frame.right,precompose]
  ring

theorem hit_pre (M : Frame K) (a b : K) (h : a ≠ 0) (u v : K) (j : Fin 11) :
    Hit x (precompose M a b h) u v j ↔ Hit x M (a*u+b*v) v j := by
  rw [Hit,Hit,left_pre,right_pre]

theorem Labels.pull (k : Labels x P' Q' N) (h : α ≠ 0)
    (p : ∀ u v, P u v ↔ P' (α*u+β*v) v) (q : ∀ u v, Q u v ↔ Q' (α*u+β*v) v) :
    Labels x P Q (precompose N α β h) := by
  constructor
  · intro u v
    rw [p,k.fast]
    exact exists_congr fun j => (hit_pre ..).symm
  intro u v
  rw [q,k.slow,left_pre]
end
end EPI.Incidence.Coble.Moments
