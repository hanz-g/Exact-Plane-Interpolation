import EPI.CobleDifference

/-! A simple zero makes a polynomial norm anisotropic. The candidate root then has a signed representative whose plane effectivity follows by actual division by its equation. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f j : R K} {z : Div} {n : ℕ}

def SimpleSection (v : Ten → K × K) (j : R K) :=
  j ∈ sections v J ∧ ∃ p, ExactOrder p j 1

theorem SimpleSection.nonzero (s : SimpleSection v j) {x y : R K}
    (h : x ≠ 0 ∨ y ≠ 0) : x^2 - j*y^2 ≠ 0 := by
  obtain ⟨p,a⟩ := s.2
  intro t
  rw [sub_eq_zero,pow_two,pow_two] at t
  have u : x ≠ 0 := by
    intro e
    rw [e,zero_mul] at t
    have z := h.resolve_left (not_not.mpr e)
    exact mul_ne_zero a.ne (mul_ne_zero z z) t.symm
  have w : y ≠ 0 := by
    intro e
    rw [e,zero_mul,mul_zero] at t
    exact mul_ne_zero u u t
  obtain ⟨m,r⟩ := exact_exists p u
  obtain ⟨l,o⟩ := exact_exists p w
  have e := r.mul r
  rw [t] at e
  have := e.unique (a.mul (o.mul o))
  omega

theorem SimpleSection.representative [IsAlgClosed K] (s : SimpleSection v j)
    (inj : Function.Injective v) (u : Actual v a f) (r : Root a)
    (p : Prime f) (c : Comparison v a b) : Effective v b := by
  obtain ⟨t,q,l⟩ := c.half_data r
  have d := c.degree r u.effective
  obtain ⟨B,N,h⟩ := u.window r inj d q l
  obtain ⟨x,x₀,y,y₀,w,z⟩ := h.difference p s.1 d t l
  have a₀ : 0 ≤ (half a b).1 := by omega
  have b₀ := shifted_pos d
  have xx := sections_mul a₀ a₀ x₀ x₀
  have yy := sections_mul b₀ b₀ y₀ y₀
  have jj := sections_mul (show 0 ≤ J.1 by decide) (by rw [Prod.fst_add];omega) s.1 yy
  rw [cancel_twists,← pow_two] at jj
  rw [← pow_two] at xx
  have ne := s.nonzero w
  have m := (sections v _).sub_mem xx jj
  obtain ⟨g,eq⟩ := z
  rw [eq] at ne m
  have e := u.forward ne (by rw [Prod.fst_add];omega) m
  rwa [c.twice,add_sub_cancel_left] at e

theorem exclude_prime [IsAlgClosed K] [CharZero K] (e : FieldOfDefinition →+* K)
    (s : SimpleSection (site (point e)) j)
    (u : Actual (site (point e)) a f) (r : Root a) : ¬Prime f := by
  intro p
  obtain ⟨b,c⟩ := r.compare e
  exact c.excluded.1 (s.representative (sites_injective e) u r p c)

end
end EPI.Incidence.Coble
