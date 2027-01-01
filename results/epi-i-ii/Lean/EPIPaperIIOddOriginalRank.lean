import EPIPaperIIOddAttainment

/-! The two simultaneous bounds for the original jet matrix, on a principal open of labelled points. -/
namespace EPI.Quartet.Cluster
noncomputable section
set_option autoImplicit false
open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter Module BiranII
open EPI.Plane EPIShared.ActualAtSitesMatrix
variable {K I J : Type*} [Field K] [CharZero K] (u : J ⊕ I → K × K)
  (n : J → ℕ) (q : I → Cluster K) (d : ℕ) [Fintype I] [Fintype J] [DecidableEq I]

theorem odd_open_dimensions (e : Function.Injective u) :
    let a := oddMinimum (planeC u n d) q (planeF u d)
    ∃ (r : ∀ i, Motion (q i)) (s : I → Scale K),
    (∀ j, Retains (r j)) ∧
    (∀ j, (q j).v.core.even = true → r j = Motion.stay (q j)) ∧
    a ≤ firstRank (aligned (planeC u n d) q (planeF u d) r s) ∧
    principalOn (chartEval affineEvaluation)
      (fun x : Labels J I → K × K => Function.Injective x ∧
        planeDim (totalWeight n q) x d + a ≤ k (planeC u n d) q (planeF u d) ∧
        coker (atSites (totalWeight n q) x d) + a ≤ z (planeC u n d) q (planeF u d)) := by
  classical
  let L := FractionRing (PowerSeries K)
  obtain ⟨r,s,keep,stay,hr,B⟩ := odd_attainment (planeC u n d) q (planeF u d)
  obtain ⟨P,hP,b⟩ := open_bound (frame K) affineEvaluation (EPI.Plane.sections K d) u n q
    r s (separate K) (eval_injective.comp e) L
  refine ⟨r,s,keep,stay,hr,P,hP,fun x hx => ⟨(b x hx).1,?_⟩⟩
  have f := (b x hx).2
  rw [jets_eq] at f
  have g := (Nat.add_le_add_right f _).trans (B L)
  refine ⟨g,?_⟩
  have a : k (planeC u n d) q (planeF u d) +
      (finrank K (Targets K n) + ∑ i, jetLength (q i).v.w) =
      finrank K (Lower K d) + z (planeC u n d) q (planeF u d) :=
    dimension (planeC u n d) q (planeF u d)
  rw [target_dimension,← total_length] at a
  have j := (atSites (totalWeight n q) x d).finrank_range_add_finrank_ker
  have t := (LinearMap.range (atSites (totalWeight n q) x d)).finrank_quotient_add_finrank
  rw [target_dimension] at t
  unfold coker
  omega

end
end EPI.Quartet.Cluster
