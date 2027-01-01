import EPI.CobleRigid

/-! Removing a negative intersection component preserves the space of sections, including the exceptional case and negative plane degree. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f j : R K} {z : Div} {n : ℕ}

theorem subtract_le (h : Effective v a) (b : Div) : h0 v (b-a) ≤ h0 v b := by
  rcases le_or_gt 0 (b-a).1 with e|e
  · obtain ⟨d,g,l,t⟩ := h
    let M : sections v (b-a) →ₗ[K] sections v b :=
      ((LinearMap.mulLeft K g).domRestrict _).codRestrict _ fun r => by
        change g * r.val ∈ sections v b
        simpa only [add_sub_cancel] using sections_mul d e l r.property
    have u : Function.Injective M := fun x y q =>
      Subtype.ext (mul_left_cancel₀ t (congrArg Subtype.val q))
    rw [h0_eq e,h0_eq (d.trans (le_of_sub_nonneg e))]
    exact LinearMap.finrank_le_finrank_of_injective u
  rw [h0_negative e]
  exact Nat.zero_le _

theorem Actual.fixed [IsAlgClosed K] (u : Actual v a f) (i : Function.Injective v)
    (p : Prime f) (m : pair b a < 0) : h0 v b = h0 v (b-a) := by
  have t := u.restrict_le i p b
  rw [Int.toNat_of_nonpos (by omega : pair b a + 1 ≤ 0),add_zero] at t
  exact le_antisymm t (subtract_le u.effective _)

theorem exceptional_pair (b : Div) (i : Ten) : pair b (exceptional i) = b.2 i := by
  simp [pair,exceptional,mul_ite]

theorem fixed_exceptional (v : Ten → K × K) (i : Ten) (m : pair b (exceptional i) < 0) :
    h0 v b = h0 v (b-exceptional i) := by
  rw [exceptional_pair] at m
  have e : ordersOf (b-exceptional i) = ordersOf b := by
    funext j
    simp only [ordersOf,Prod.snd_sub,Pi.sub_apply,exceptional]
    split
    · subst j;omega
    simp
  have k : sections v (b-exceptional i) = sections v b := by
    rw [sections,sections,e,Prod.fst_sub,exceptional_degree,sub_zero]
  rw [h0,h0,k,Prod.fst_sub,exceptional_degree,sub_zero]

theorem Component.fixed [IsAlgClosed K] (u : Component v a)
    (i : Function.Injective v) (m : pair b a < 0) : h0 v b = h0 v (b-a) := by
  cases u with
  | atInfinity =>
    rw [commute,plane_pair] at m
    rw [h0_negative m,h0_negative (a:=b-plane) (by change b.1 - 1 < 0;omega)]
  | exceptional j => exact fixed_exceptional v j m
  | curve h p => exact h.fixed i p m

end
end EPI.Incidence.Coble
