import EPI.BridgeWeight
import EPI.BridgeFaithful

/-! Along the two endpoint axes the conic is invertible. This gives a uniform description of the weighted forms for the selected pencil. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}

def bidegree (m : ℕ) (F : Bin (Bin K)) : Prop :=
  F.IsHomogeneous m ∧ ∀ a b : Bin K, a.IsHomogeneous 2 → b.IsHomogeneous 2 →
    (atPair a b F).IsHomogeneous (4*m)

theorem coprime [CharZero K] : IsRelPrime (axis K) (conic K) := by
  refine IsRelPrime.mul_left (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr ?_)
    (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr ?_)
  · intro d
    have h := map_dvd (atPair (0:K) 1) d
    rw [pair_left,zero_dvd_iff,conic_value] at h
    norm_num at h
  intro d
  have h := map_dvd (atPair (1:K) 0) d
  rw [pair_right,zero_dvd_iff,conic_value] at h
  norm_num at h

theorem specified (l : P.IsHomogeneous m) (i : s.IsHomogeneous 2) (j : q.IsHomogeneous 2) :
    bidegree m (change s q (MvPolynomial.map C P)) := by
  refine ⟨change_hom s q (l.map _),fun a b d e => ?_⟩
  rw [pair_change]
  change (trace (s*a) (s*b+q*a) P).IsHomogeneous _
  rw [trace_eq]
  exact plug_hom (n:=4) l (i.mul d) ((i.mul e).add (j.mul d))

theorem frame_criterion [CharZero K] (h : bidegree m F) :
    weighted (axis K) (conic K) m F ↔ generated (axis K) (conic K) m F := by
  refine weighted_criterion 1 1 (axis_form K) (by rw [axis_value,one_mul]) coprime h.1 ?_
  intro a b
  rw [pair_change]
  apply h.2
  · rw [mul_comm]
    exact (axis_form K).C_mul _
  rw [mul_comm (axis K),mul_comm (-conic K)]
  exact ((axis_form K).C_mul _).add ((conic_form K).neg.C_mul _)

end
end EPI.Incidence.Coble.Bridge
