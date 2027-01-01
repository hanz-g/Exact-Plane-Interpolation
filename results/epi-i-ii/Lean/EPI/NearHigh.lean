import EPI.NearPairing

/-! The upper endpoint at actual affine and infinitely near marks. The
only numerical inputs are nonnegative intersection and the strict norm bound. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine

open EPI.Endpoint EPI.Collision
variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J]
  (u : J ⊕ I → K × K) (n b : J → ℕ) (q : I → Cluster K)
  (w y : I → Orders) (keep : I → Bool)

theorem inputs (a : PlaneNef (above n) q (shiftMarks w keep) keep u)
    (s : Supported w keep) (f : R K) (h : f ≠ 0) :
    TestsOn u (ideals u n q w) (normSq (vector (above n) (shiftMarks w keep))) f := by
  choose b t x using fun j => local_power (u (.inl j)) (n j) h
  choose y m z r using fun i => local_node (q i) (u (.inr i)) (w i)
    (feasible_initial u n q w keep a i) h
  have g : Supported y keep := fun i l => z i (s i l)
  have e : EffectiveAt b q y u f.totalDegree := by
    refine ⟨f,h,(mem_planeSystem ..).mpr ⟨le_rfl,t,fun i => ?_⟩⟩
    exact (node_iff ..).mp (m i)
  refine ⟨localC n b w y,localE b y,cauchy n b w y keep g,?_,?_⟩
  · rw [sumC _ _ _ _ _ g]
    exact a.intersection b y g _ e
  intro i
  cases i with
  | inl j => exact x j
  | inr i => exact r i

theorem upper_endpoint (hp : Function.Injective u)
    (a : PlaneNef (above n) q (shiftMarks w keep) keep u) (s : Supported w keep)
    {d : ℕ} (t : normSq (vector (above n) (shiftMarks w keep)) < (d+3)^2) :
    dimensions u n q w (d+1) + jetLength (vector n w) = tri (d+1) := by
  have z := high u _ hp (supports u n q w) t (inputs u n q w keep a s)
  rw [actual_system,actual_length u n q w (feasible_initial u n q w keep a)] at z
  exact z

end
end EPI.Adjoint.Near
