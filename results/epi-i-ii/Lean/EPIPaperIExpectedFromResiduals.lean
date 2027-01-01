import EPIPaperIComparisonEuler
import EPIPaperIContactRankTests

/-! Numerical conclusion of Proposition 3.2. Upper bounds on the two
residual dimensions suffice. The expected lower bound comes from the
jet map itself. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open FastCurve Cusp BiranII EPIShared.ActualAtSitesMatrix
variable {D T : Div}

open Module Marked Image Bridge
variable {K : Type*} [Field K] {v : Ten → K × K}
variable {ef es : ℤ}

theorem target_euler (e : euler T - euler D = ef + es)
    (hs : pair T slow ≤ ef + es) (hf : ef + es ≤ pair T fast - 1)
    (rf : (finrank K (sections v (T-fast)) : ℤ) ≤ max 0 (euler (T-fast)))
    (rs : (finrank K (sections v (T-slow)) : ℤ) ≤ max 0 (euler (T-slow))) :
    Target v T ef es (pair T slow) ≤ max 0 (euler D) := by
  rw [euler_fast] at rf
  rw [euler_slow] at rs
  unfold Target
  omega

theorem upper_exact (d : 0 ≤ D.1)
    (h : (genericDim (ordersOf D) (D.1.toNat+1) : ℤ) ≤ max 0 (euler D)) :
    genericDim (ordersOf D) (D.1.toNat+1) = tri (D.1.toNat+1) - jetLength (ordersOf D) ∧
    PrimeTest (ordersOf D) (D.1.toNat+1) := by
  have le := jet_euler d
  have eq := expected_le (D.1.toNat+1) (ordersOf D)
  refine (and_iff_left_of_imp (genericDim_eq_iff _ _).mp).mpr ?_
  omega

theorem euler_loss (d : 0 ≤ D.1) {l : ℕ}
    (h : (genericDim (ordersOf D) (D.1.toNat+1) : ℤ) ≤ max 0 (euler D) + l) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤
      tri (D.1.toNat+1) - jetLength (ordersOf D) + l := by
  have le := jet_euler d
  omega

end
end EPI.Incidence.Coble.TwoWeights
