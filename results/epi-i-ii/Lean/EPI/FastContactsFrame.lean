import EPI.FastContactsLineLabels

/-! A frame on a normal ruling identifies the distinguished direction with the original quotient. Independent columns suffice for labelling every other direction. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

variable {q₀ : Bin K} {r₀ s₀ : K} {k₀ k₁ : K} {j₀ j₁ : Fin 11}

structure Frame (K : Type*) [Field K] where
  s : K
  r : K
  q : K
  t : K
  invertible : s*t - r*q ≠ 0

variable {M : Frame K}

def Frame.left (M : Frame K) (a b : K) := M.s*a + M.r*b
def Frame.right (M : Frame K) (a b : K) := M.q*a + M.t*b
def Hit (x : Point K) (M : Frame K) (a b : K) (j : Fin 11) :=
  M.right a b = parameters x j * M.left a b

theorem hit_ne (h : Hit x₀ M a b j₀) (l : a ≠ 0 ∨ b ≠ 0) : M.left a b ≠ 0 := by
  intro n
  have k : M.right a b = 0 := by rw [h,n,mul_zero]
  unfold Frame.left at n
  unfold Frame.right at k
  rcases l with p|p
  · apply mul_ne_zero M.invertible p
    linear_combination M.t*n - M.r*k
  · apply mul_ne_zero M.invertible p
    linear_combination M.s*k - M.q*n

theorem hit_unique (o : Marked.Open x₀) (d : EPI.Incidence.value Marked.system x₀ = 0)
    (l : a ≠ 0 ∨ b ≠ 0) (h : Hit x₀ M a b j₀) (k : Hit x₀ M a b j₁) : j₀ = j₁ :=
  parameter_inj d o (mul_right_cancel₀ (hit_ne h l) (h.symm.trans k))

theorem hit_direction (h : Hit x₀ M a b j₀) (k : Hit x₀ M r₀ s₀ j₀) :
    a*s₀ = b*r₀ := by
  have u : M.left a b * M.right r₀ s₀ = M.left r₀ s₀ * M.right a b := by
    rw [h,k];ring
  unfold Frame.left Frame.right at u
  apply mul_left_cancel₀ M.invertible
  linear_combination u

theorem hit_exists (x : Point K) (M : Frame K) (j : Fin 11) :
    ∃ a b, (a ≠ 0 ∨ b ≠ 0) ∧ Hit x M a b j := by
  let p := parameters x j
  refine ⟨M.t - p*M.r,p*M.s - M.q,?_,?_⟩
  · by_contra! h
    apply M.invertible
    linear_combination M.s * h.1 + M.r * h.2
  unfold Hit Frame.right Frame.left p
  ring

end
end EPI.Incidence.Coble.FastContacts
