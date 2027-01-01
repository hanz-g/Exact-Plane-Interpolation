import EPI.SeamSplitAway

/-! Transport a known frame across a simultaneous overlap and restore its normalization column. -/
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

def resize (P : Frame K) (c : K) (n : c ≠ 0) : Frame K where
  s := c*P.s
  r := c*P.r
  q := c*P.q
  t := c*P.t
  invertible := by
    rw [show c*P.s*(c*P.t)-c*P.r*(c*P.q) = c^2*(P.s*P.t-P.r*P.q) by ring]
    exact mul_ne_zero (pow_ne_zero _ n) P.invertible

theorem resize_reads (p : Reads e D E (residue z) M) (n : a ≠ 0) :
    Reads e D E (residue z) (resize M a n) := by
  have k : Multiple ⟨a*M.s,a*M.r,a*M.q,a*M.t⟩ M := by
    refine ⟨a,n,fun u v => ?_⟩
    simp only [Matrix2.left,Matrix2.right,FastContacts.Frame.left,FastContacts.Frame.right]
    exact ⟨by ring,by ring⟩
  exact ⟨fun u v => (p.fast u v).trans (exists_congr fun j => (k.hit _ _ _ j).symm),
    fun u v => (p.slow u v).trans (k.pole u v).symm⟩

theorem moved (p : Matches D E (residue z) D' E' (residue z') a b) (s : Located e D' E' z' ν)
    (h : eval z (residualBase D) = 0) (t : E.base = D.base) : Located e D E z ν := by
  obtain ⟨M,k⟩ := s.frame
  have j := resize_reads (p.back (k.reads s.center s.same)) (inv_ne_zero p.unit)
  have u : eval z (residualBase E) = 0 := by rw [residualBase,t];exact h
  refine ⟨h,t,_,⟨fun x y => (at_model h x y).symm.trans (j.fast x y),
    fun x y => (at_model u x y).symm.trans (j.slow x y)⟩,?_,?_⟩
  · change a⁻¹ * (M.s*a) = _
    rw [mul_comm M.s,inv_mul_cancel_left₀ p.unit,k.axis_eq]
  change a⁻¹ * (M.q*a) = _
  rw [mul_comm M.q,inv_mul_cancel_left₀ p.unit,k.quad_eq]
end
end EPI.Incidence.Coble.SplitSections
