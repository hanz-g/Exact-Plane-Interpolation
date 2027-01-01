import EPI.CoblePieces

/-! An additive induction principle for effective classes with arbitrary signed coefficients. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

theorem slack_split (h : 0 ≤ a.1) (t : ∀ i, a.2 i ≤ 0) :
    a = a.1.toNat • plane + ∑ i, (-a.2 i).toNat • exceptional i := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp [Prod.fst_sum,plane,Int.toNat_of_nonneg h]
  simp [Prod.snd_sum,plane,exceptional,mul_ite]
  have := t j
  omega

theorem Effective.induction {P : Div → Prop} (h : Effective v a)
    (z : P 0) (g : ∀ x, Component v x → P x)
    (m : ∀ x y, P x → P y → P (x+y)) : P a := by
  have mult {x : Div} (k : Component v x) (n : ℕ) : P (n • x) := by
    induction n with
    | zero => rwa [zero_smul]
    | succ n ih => rw [succ_nsmul]; exact m _ _ ih (g _ k)
  have slack {x : Div} (d : 0 ≤ x.1) (w : ∀ i, x.2 i ≤ 0) : P x := by
    rw [slack_split d w]
    exact m _ _ (mult .atInfinity _) (sum_induction _ _ m z
      (fun i _ => mult (.exceptional i) _))
  have curve {x : Div} {f : R K} (s : Actual v x f) : P x := by
    induction f using UniqueFactorizationMonoid.induction_on_prime generalizing x with
    | h₁ => exact (s.nz rfl).elim
    | h₂ f r => rwa [s.unique (actual_unit _ r)]
    | h₃ f p t u ih =>
      obtain ⟨b,l⟩ := actual_exists v u.ne_zero
      obtain ⟨c,r⟩ := actual_exists v t
      rw [s.unique (l.mul r)]
      exact m _ _ (g _ (.curve l u)) (ih r)
  obtain ⟨b,_,s,d,w⟩ := h.actual
  have j : P (a-b) := slack (sub_nonneg.mpr d) (fun i => sub_nonpos.mpr (w i))
  simpa only [add_sub_cancel] using m _ _ (curve s) j

end
end EPI.Incidence.Coble
