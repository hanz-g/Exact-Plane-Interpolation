import BiranIINativeProjectiveMatchingBigChart
import BiranIINativeSelectedMarkedDirectionCorner
import BiranIINativeTopJetTraceDefects
import BiranIIDefects

/- Paper II, Theorem 3.1. Keep H, weights and all original sites fixed.
   The moving family and the minimum may use different good matrices. -/
namespace BiranII.JointGluing
open BiranII BiranII.NativeMatrixMovedJetRows BiranII.NativeMatrixMovedMatchingBlock
open BiranII.NativeMatrixMovedTraceInvariants BiranII.NativeMatrixMovedMatchingMinimum
open BiranII.NativeMatrixMovedMatchingRankOpen BiranII.NativeProjectiveMatrixMatching
open BiranII.NativeProjectiveMatchingBigChart BiranII.NativeSelectedMarkedDirectionCorner
open BiranII.NativeTopJetTraceDefects Module LinearMap
set_option autoImplicit false
universe u v w z
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {J : ι → Type w}
variable {V : Type z} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem dense_minimum_of_original_corner (F : ∀ i, Finset (J i)) (n : ∀ i, J i → ℕ) (p : ∀ i, J i → k × k)
    (d : ι → ℕ) (H : Finset ι → ℤ) (u : ℤ) (r : ∀ i, V →ₗ[k] Layer k (d i))
    (ho : ∀ T, outerCount r T = H T) :
    let NN (i : ι) (a : F i) := n i a.val
    let PP (i : ι) (a : F i) := p i a.val
    let β (i : ι) : ℕ := finrank k (ker (atSites (NN i) (PP i) (d i)))
    let c (i : ι) : ℤ := (codim (range (selectedMovedTrace F n p d i)) : ℤ)
    let M := matrixMovedSeamDim d NN PP r
    bestCorner H c Finset.univ ∅ u →
      ∃ (x₀ : ProjectiveMotionVariable ι → k) (Δ : ProjectiveMotionRing k ι),
        MvPolynomial.eval x₀ Δ ≠ 0 ∧
        Dense (PrimeSpectrum.basicOpen Δ : Set (PrimeSpectrum (ProjectiveMotionRing k ι))) ∧
        (∀ q, u + ∑ i, (β i : ℤ) ≤ (M q : ℤ)) ∧
        (∀ x, MvPolynomial.eval x Δ ≠ 0 →
          originalMotionBigCell (normalizedMotionMatrix x) ∧
          (M (normalizedMotionMatrix x) : ℤ) = u + ∑ i, (β i : ℤ)) := by
  classical
  intro NN PP β c M hu
  obtain ⟨x₀, Δ, hx, hd, _, hbest, hmin, hgood⟩ :=
    actual_original_projective_matching_dense_big_chart (Module.finBasis k V) d NN PP r
  have hb : fixedTraceBeta d NN PP = β :=
    funext fun i => actual_topJetTrace_beta_dimension (NN i) (PP i) (d i)
  rw [funext ho, hb] at hbest
  have hm : maximumAt (corner H c)
      ((M (normalizedMotionMatrix x₀) : ℤ) - ∑ i, (β i : ℤ)) := best_iff.mp hbest
  obtain ⟨hu', T, ht⟩ := best_iff.mp hu
  obtain ⟨hm', S, hs⟩ := hm
  have he : (M (normalizedMotionMatrix x₀) : ℤ) = u + ∑ i, (β i : ℤ) :=
    sub_eq_iff_eq_add.mp (le_antisymm (hs ▸ hu' S) (ht ▸ hm' T))
  refine ⟨x₀, Δ, hx, hd, fun q => ?_, fun x h => ?_⟩
  · rw [← he]
    exact Int.ofNat_le.mpr (hmin q)
  · exact ⟨(hgood x h).1, (congrArg Int.ofNat (hgood x h).2).trans he⟩

end BiranII.JointGluing
