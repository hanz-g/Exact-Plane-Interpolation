import EPI.SeamMomentsPermutation

/-! Two nonsingular frames taking the same line to infinity differ by a scalar and an affine coordinate change. -/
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

structure Change (M N : Frame K) (r α β : K) : Prop where
  scale : r ≠ 0
  linear : α ≠ 0
  left : ∀ u v, N.left u v = r*M.left u v
  right : ∀ u v, N.right u v = r*(α*M.right u v + β*M.left u v)

theorem common_pole (k : ∀ u v, M.left u v = 0 → N.left u v = 0) :
    ∃ r α β, Change M N r α β := by
  have d : N.r*M.s - N.s*M.r = 0 := by
    have e := k (-M.r) M.s (by unfold Frame.left;ring)
    unfold Frame.left at e
    linear_combination e
  let δ := M.s*M.t - M.r*M.q
  let c := N.s*M.t - N.r*M.q
  let y := N.t*M.s - N.q*M.r
  let w := N.q*M.t - N.t*M.q
  have l : δ ≠ 0 := M.invertible
  have e : c*y = δ*(N.s*N.t - N.r*N.q) := by
    unfold c y δ
    linear_combination (M.t*N.q-M.q*N.t)*d
  have a : c*y ≠ 0 := e ▸ mul_ne_zero l N.invertible
  have b := left_ne_zero_of_mul a
  refine ⟨c/δ,y/c,w/c,div_ne_zero b l,div_ne_zero (right_ne_zero_of_mul a) b,?_,?_⟩
  · intro u v
    rw [div_mul_eq_mul_div,eq_div_iff l]
    unfold Frame.left c δ
    linear_combination (M.t*v + M.q*u)*d
  intro u v
  unfold Frame.right Frame.left
  field_simp
  unfold y w δ
  ring
end
end EPI.Incidence.Coble.Moments
