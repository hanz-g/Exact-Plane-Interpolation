import EPIActualDiskPlaneTests
import EPIStableMarkedDisk

/-! A single joint plane bound controls the whole arc, including the equality case. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts
variable {v : Ten → K × K}
variable {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

structure Estimate (e : Function.Injective (centres b)) (D : Div) (w M : ℕ) : Prop where
  lower : genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (imageAt e D w)
  upper : finrank K (imageAt e D w) ≤ M
  full : M ≤ (euler D).toNat →
    M = genericDim (ordersOf D) (D.1.toNat+1) ∧
    PrimeTest (ordersOf D) (D.1.toNat+1) ∧ Whole e D w ∧
    ∀ k : ℕ, finrank K (Global D b (w+k)) = finrank K (Global D b w) + k*M

theorem estimate (d : 0 ≤ D.1) {M : ℕ} (h : finrank K (imageAt e D w) ≤ M) :
    Estimate e D w M := by
  have t := (bounds e D w).1
  refine ⟨t,h,fun l => ?_⟩
  obtain ⟨_,_,eq,pr⟩ := sharp e d (h.trans l)
  have m := le_antisymm (l.trans_eq eq.symm) (t.trans h)
  obtain ⟨u,_,g⟩ := minimum e (h.trans_eq m)
  exact ⟨m,pr,u,fun k => (g k).trans (congrArg (fun r => finrank K (Global D b w) + k*r) m.symm)⟩

def Tests (v : Ten → K × K) (f s : Bin K) (W : Variables → PowerSeries K)
    (q p : ℕ) : Prop :=
  ∃ e : Function.Injective (centres (marksOf W)),
  ∀ r l, leadingClass v fast q (marksOf W) (fstEq W) = classOfRow v fast r →
    leadingClass v slow p (marksOf W) (sndEq W) = classOfRow v slow l →
    ∀ (D : Div) (a c w : ℕ), 0 ≤ D.1 → 0 < a → 0 < c → q*a ≤ w → p*c ≤ w →
      Estimate e D w (planeCount D v f s r l q p a c)

theorem all_tests [Infinite K] (e : Function.Injective v)
    (X : Actual v fast f) (Y : Actual v slow s) (cop : IsRelPrime f s)
    (h : centres (marksOf W) = v) (hq : 0 < q) (hp : 0 < p)
    (fx : fibre K (fastOf W) = f) (sy : fibre K (slowOf W) = s)
    (xt : truncated fast (marksOf W) (q-1) (fastOf W))
    (yt : truncated slow (marksOf W) (p-1) (slowOf W)) :
    Tests v f s W q p := by
  subst v
  exact ⟨e, fun _ _ hr hl _ _ _ _ d ha hc wf ws =>
    estimate e d (plane_limit e X Y cop rfl fx sy xt yt hr hl d hq hp ha hc wf ws)⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
