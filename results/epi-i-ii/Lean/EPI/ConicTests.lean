import EPI.ConicFactor

/-! A regular family for the four tests at once, independent of the lift. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open Polynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

variable {v : Diagram}

variable {o : Cluster K} {e : ℕ}

variable {h k : K} {n : ℕ}
namespace Trace

variable {u v : K → K × K}

theorem gate (r : Trace s x h u v) (j p m n q : ℕ)
    (hp : j ≤ p → q = m+n) (P : R K) :
    ∃ y : K → K[X], Family y ∧ ∀ᶠ t in cofinite,
      ∀ f : R K, f.totalDegree ≤ q → top q f = P →
        f ∈ markedIdeal (u t)^m → f ∈ markedIdeal (v t)^n →
        checkEdge j p s x h f = y t := by
  by_cases e : j ≤ p
  · rw [hp e]
    refine ⟨_,regular r m n P,?_⟩
    filter_upwards [impose r m n] with t eq
    intro f hf hP a b
    rw [checkEdge,ite_eq_left e,← hP]
    exact eq f hf a b
  · exact ⟨_,Family.fixed 0,Eventually.of_forall fun t f _ _ _ _ => by
      rw [checkEdge,ite_eq_right e,LinearMap.zero_apply]⟩

end Trace

theorem pairFamily {L M : Type*} [AddCommGroup L] [Module K L]
    [AddCommGroup M] [Module K M] {x : K → L} {y : K → M}
    (a : Family x) (b : Family y) : Family fun t => (x t,y t) := by
  simpa only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk,
    add_zero,zero_add] using (a.map (LinearMap.inl K L M)).add (b.map (LinearMap.inr K L M))

namespace Model
variable (w : Model o s)
open Residual

theorem tested (j : ℕ) (P : R K) :
    ∃ y : K → Tests K, Family y ∧ ∀ᶠ t in cofinite, ∀ f : R K,
      f.totalDegree ≤ o.v.rest j → top (o.v.rest j) f = P →
      o.v.residual (w.seed.a t) (w.seed.b t) (w.seed.c t) (w.seed.d t) j f →
      w.tests j f = y t := by
  obtain ⟨a,ha,ea⟩ := Trace.gate w.ab _ _ _ _ _ (Residual.ab o.v j) P
  obtain ⟨b,hb,eb⟩ := Trace.gate w.ac _ _ _ _ _ (Residual.ac o.v j) P
  obtain ⟨c,hc,ec⟩ := Trace.gate w.third _ _ _ _ _ (Residual.third o.v j) P
  refine ⟨_,pairFamily (Family.fixed P) (pairFamily ha (pairFamily hb hc)),?_⟩
  filter_upwards [ea,eb,ec] with t u v r
  intro f h e g
  have z := (marks _ _).mp g
  have d := third_marks g
  exact Prod.ext e (Prod.ext (u f h e z.one z.two)
    (Prod.ext (v f h e z.one z.three) (r f h e d.1 d.2)))

end Model

end
end EPI.Quartet.Conic
