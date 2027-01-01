import EPIEllipticMarkedCubicPhysicalMultiplier

/-! Recover the quotient exponent directly from the intersection pairing, with the actual permutation of finite pairs. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Coble.FirstNormalNativeConductor
open EPI.Elliptic
variable (e : Fld →+* K)
open FastCurve EPI.Mixed
open Finset
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Normal

theorem sum_finite_pairs (m : Ten → ℤ) :
    ∑ i, m (indexOf i) = ∑ i : Fin 9, m i.succ := by
  let σ := Equiv.ofBijective actualOriginalFiniteMarkLabel actual_original_finite_mark_label_bijective
  have h : ∀ i, (σ i).succ = indexOf i := actual_original_finite_mark_label_succ
  simp_rw [← h]
  exact Equiv.sum_comp σ (fun i => m i.succ)

theorem old_degree (D : Coble.Div) (u : (oldClass D).2 0 = 0) :
    Kdot D = 3*(oldClass D).1 - ∑ i, (oldClass D).2 (indexOf i) := by
  have h : Kdot (oldClass D) = -Kdot D := by
    rw [oldClass,Kdot,pair_add,pair_scale,show pair canonical canonical = -1 by decide +kernel]
    unfold Kdot
    ring
  rw [sum_finite_pairs]
  have q : Kdot (oldClass D) = (oldClass D).1*(-3) + ∑ i : Fin 9, (oldClass D).2 i.succ := by
    simp only [Kdot,pair,canonical,Ten,Fin.sum_univ_succ,u,mul_neg,mul_one,
      zero_add,Finset.sum_neg_distrib,sub_neg_eq_add]
  linarith

theorem adjusted_degree (D : Coble.Div) :
    Kdot (D + (numbers D).x • fast) =
      3*(adjusted D).1 - ∑ i, (adjusted D).2 (indexOf i) :=
  old_degree _ (adjusted_data D).2.1

theorem pole_degrees :
    Kdot (canonical-fast) = -12 ∧
    (oldClass (canonical-fast)).1 = 2 ∧ (oldClass (canonical-fast)).2 0 = 0 ∧
    ∀ i, (oldClass (canonical-fast)).2 (indexOf i) = 2 := by
  have h : ∀ i : Fin 9, (oldClass (canonical-fast)).2 i.succ = 2 := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro i
  rw [← actual_original_finite_mark_label_succ]
  exact h _

end
end EPI.Elliptic.MarkedCubic
