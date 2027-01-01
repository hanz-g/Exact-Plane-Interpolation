import EPI.NearHigh

/-! Plane endpoint bounds for ordinary centres and three distinct first-near directions, proved
directly for polynomial sections. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

open EPI.Collision EPIShared.ActualAtSitesMatrix
variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J]
  (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (keep : I → Bool)

def NefPair (w : I → Orders) : Prop :=
  PlaneNef n q w keep u ∧ PlaneNef (above n) q (shiftMarks w keep) keep u

theorem test_of_nef (hp : Function.Injective u) {w : I → Orders}
    (h : NefPair u n q keep w) :
    Controlled u n q (count J keep) w := by
  refine ⟨length_identity _,PlaneNef.low n q w keep u h.1,?_⟩
  intro d a
  rw [← shifted_norm n w keep h.1.support] at a
  exact (EPI.Adjoint.Near.upper_endpoint u n q w keep hp h.2 h.1.support a).le

theorem endpoints (hp : Function.Injective u) {w : I → Orders} {d : ℕ}
    (h : NefPair u n q keep w)
    (e : Special (dimensions u n q w) (jetLength (vector n w)) d) :
    (Estimate (dimensions u n q w) (jetLength (vector n w)) d
        (normSq (vector n w)) (total (vector n w)) ∨
      Estimate (dimensions u n q w) (jetLength (vector n w)) d
        (normSq (vector (above n) (shiftMarks w keep))) (total (vector n w)+count J keep)) ∧
    Estimate (dimensions u n q w) (jetLength (vector n w)) d
        (normSq (vector n w)) (total (vector n w)+count J keep) := by
  rw [shifted_norm n w keep h.1.support]
  have t := test_of_nef u n q keep hp h
  exact ⟨t.either_bound (leading_growth ..) e,t.bound (leading_growth ..) e⟩

end
end EPI.Quartet.Criteria
