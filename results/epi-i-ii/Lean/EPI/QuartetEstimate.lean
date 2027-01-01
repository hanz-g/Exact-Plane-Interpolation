import EPI.QuartetPlane
import EPI.GenericDim

/-! Unconditional bound for any separated centers and any chosen rates.
The derivative is the first obstruction of the actual normalized family. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Plane EPIShared.ActualAtSitesMatrix EPI.Collision LinearMap
namespace Cluster
variable {I J : Type*} [CharZero K] (u : J ⊕ I → K × K)
  (n : J → ℕ) (q : I → Cluster K) (d : ℕ) [Fintype I] [Fintype J]

abbrev initial := T (planeC u n d) q (planeF u d)

theorem open_estimate (e : Function.Injective u) :
    principalOn (chartEval affineEvaluation)
      (fun x : Labels J I → K × K => Function.Injective x ∧
        planeDim (totalWeight n q) x d + firstRank (initial u n q d) ≤
          k (planeC u n d) q (planeF u d)) := by
  let L := FractionRing (PowerSeries K)
  obtain ⟨P,hP,b⟩ := open_bound (frame K) affineEvaluation (sections K d) u n q
    (fun i => Motion.stay (q i)) (fun i => (q i).pace) (separate K) (eval_injective.comp e) L
  refine ⟨P,hP,fun x hx => ⟨(b x hx).1,?_⟩⟩
  have f := (b x hx).2
  rw [jets_eq] at f
  exact (Nat.add_le_add_right f _).trans (obstruction (planeC u n d) q (planeF u d) L)

theorem plane_estimate (e : Function.Injective u) :
    genericDim (totalWeight n q) d + firstRank (initial u n q d) ≤
      k (planeC u n d) q (planeF u d) := by
  obtain ⟨_,⟨x,hx⟩,b⟩ := open_estimate u n q d e
  exact (Nat.add_le_add_right (genericDim_le _ x _) _).trans (b x hx).2

theorem plane_rank (e : Function.Injective u)
    (h : min (k (planeC u n d) q (planeF u d)) (z (planeC u n d) q (planeF u d))
         ≤ firstRank (initial u n q d)) (L : Type*) [Field L] [CharZero L] :
    genericExact L (totalWeight n q) d := by
  obtain ⟨_,⟨x,hx⟩,b⟩ := open_estimate u n q d e
  have c := (b x hx).2
  have a : k (planeC u n d) q (planeF u d) +
      (finrank K (Targets K n) + ∑ i, jetLength (q i).v.w) =
      finrank K (Lower K d) + z (planeC u n d) q (planeF u d) :=
    dimension (planeC u n d) q (planeF u d)
  rw [target_dimension,← total_length,lower_dimension] at a
  apply genericExact_of_exact_over (p:=x)
  exact le_antisymm (by omega) (space_lower _ _ _)

theorem plane_central (e : Function.Injective u)
    (h : min (k (planeC u n d) q (planeF u d)) (z (planeC u n d) q (planeF u d)) = 0)
    (L : Type*) [Field L] [CharZero L] : genericExact L (totalWeight n q) d :=
  plane_rank u n q d e (h.trans_le (Nat.zero_le _)) L

end Cluster

end
end EPI.Quartet
