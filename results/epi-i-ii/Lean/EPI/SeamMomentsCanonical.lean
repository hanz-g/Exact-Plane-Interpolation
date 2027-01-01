import EPI.SeamMomentsFrame

/-! A pole and the unordered marked fast roots already determine the projective frame. The entire labeling is therefore intrinsic. -/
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

def Preserves (x : Point K) (M N : Frame K) :=
  ∀ u v, u ≠ 0 ∨ v ≠ 0 → (∃ j, Hit x M u v j) → ∃ k, Hit x N u v k

theorem Change.hits (c : Change M N r α β) {i j : Fin 11} (n : u ≠ 0 ∨ v ≠ 0)
    (h : Hit x M u v i) (k : Hit x N u v j) :
    parameters x j = α * parameters x i + β := by
  have y := hit_ne h n
  unfold Hit at h k
  rw [c.left,c.right,h] at k
  apply mul_right_cancel₀ (mul_ne_zero c.scale y)
  linear_combination -k

theorem Change.preserves (c : Change M N r α β) (h : Preserves x M N) (i : Fin 11) :
    ∃ j, parameters x j = α * parameters x i + β := by
  obtain ⟨u,v,b,j⟩ := hit_exists x M i
  obtain ⟨k,l⟩ := h _ _ b ⟨i,j⟩
  exact ⟨k,c.hits b j l⟩

theorem canonical [CharZero K] (e : FieldOfDefinition →+* K)
    (p : ∀ u v, M.left u v = 0 → N.left u v = 0)
    (w : Preserves (point e) M N) : ∃ r, Change M N r 1 0 := by
  obtain ⟨r,a,b,c⟩ := common_pole p
  obtain ⟨rfl,rfl⟩ := marked_rigid e c.linear (c.preserves w)
  exact ⟨r,c⟩

theorem label_independent [CharZero K] (e : FieldOfDefinition →+* K)
    (p : ∀ u v, M.left u v = 0 → N.left u v = 0)
    (w : Preserves (point e) M N) (u v : K) (j : Fin 11) :
    Hit (point e) M u v j ↔ Hit (point e) N u v j := by
  obtain ⟨r,c⟩ := canonical e p w
  rw [Hit,Hit,c.right,c.left,one_mul,zero_mul,add_zero,mul_left_comm (parameters _ _) r]
  exact (mul_right_inj' c.scale).symm
end
end EPI.Incidence.Coble.Moments
