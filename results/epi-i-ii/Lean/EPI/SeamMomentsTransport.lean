import EPI.SeamMomentsLabels

/-! The transition need only send roots to roots in the forward direction. It then preserves the full ruling on every normal direction. -/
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

variable [CharZero K]

theorem Labels.compare (k : Labels (point e) P Q M) (l : Labels (point e) P' Q' N)
    (h : α ≠ 0) (a : ∀ u v, P u v → P' (α*u+β*v) v)
    (b : ∀ u v, Q u v → Q' (α*u+β*v) v) :
    ∃ r, Change M (precompose N α β h) r 1 0 := by
  apply canonical e
  · intro u v d
    rw [left_pre]
    exact (l.slow _ _).mp (b u v ((k.slow _ _).mpr d))
  intro u v _ t
  obtain ⟨i,o⟩ := (l.fast _ _).mp (a u v ((k.fast _ _).mpr t))
  exact ⟨i,(hit_pre ..).mpr o⟩

theorem Labels.proportional (k : Labels (point e) P Q M) (l : Labels (point e) P' Q' N)
    (h : α ≠ 0) (a : ∀ u v, P u v → P' (α*u+β*v) v)
    (b : ∀ u v, Q u v → Q' (α*u+β*v) v) : ∃ r : K, r ≠ 0 ∧
      ∀ u v, N.left (α*u+β*v) v = r*M.left u v ∧ N.right (α*u+β*v) v = r*M.right u v := by
  obtain ⟨r,t⟩ := k.compare l h a b
  refine ⟨r,t.scale,fun u v => ?_⟩
  rw [← left_pre N α β h,← right_pre N α β h,t.left,t.right,one_mul,zero_mul,add_zero]
  exact ⟨rfl,rfl⟩

theorem Labels.transport (k : Labels (point e) P Q M) (l : Labels (point e) P' Q' N)
    (h : α ≠ 0) (a : ∀ u v, P u v → P' (α*u+β*v) v)
    (b : ∀ u v, Q u v → Q' (α*u+β*v) v) (u v : K) (j : Fin 11) :
    Hit (point e) M u v j ↔ Hit (point e) N (α*u+β*v) v j := by
  obtain ⟨r,n,w⟩ := k.proportional l h a b
  rw [Hit,Hit,(w u v).1,(w u v).2,mul_left_comm (parameters _ _) r]
  exact (mul_right_inj' n).symm
end
end EPI.Incidence.Coble.Moments
