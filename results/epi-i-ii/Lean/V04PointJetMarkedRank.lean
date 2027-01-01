import V04PointJetTaylorLinear
import V04PointJetLocalRing
import V04ClippedJetRankBound

namespace PlanarI.V04.PointJet.Triangular
open scoped BigOperators
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F]

/-- Ten marked point rows, with negative multiplicities clipped. -/
abbrev MarkedRows (c : Fin 10 → ℤ) := Σ p : Fin 10, Index (c p).toNat

theorem card_markedRows (c : Fin 10 → ℤ) :
    Fintype.card (MarkedRows c) = clippedJetCount c := by
  change Fintype.card (Σ t : Fin 10, Index (c t).toNat) = _
  rw [Fintype.card_sigma]
  unfold clippedJetCount
  apply Finset.sum_congr rfl
  intro t _
  exact card_index _

/-- Each row uses the actual translated polynomial coefficient at its own point. -/
def markedJets (a : Fin 10 → Fin 2 → F) (d : ℕ) (c : Fin 10 → ℤ) :
    (Index (d+1) → F) →ₗ[F] (MarkedRows c → F) :=
  LinearMap.pi fun r =>
    (LinearMap.proj r.2).comp ((jetsAt (a r.1) (c r.1).toNat).comp (polynomialOfVector (d+1)))

theorem markedJets_ker_iff (a : Fin 10 → Fin 2 → F) (d : ℕ) (c : Fin 10 → ℤ)
    (v : Index (d+1) → F) :
    v ∈ LinearMap.ker (markedJets a d c) ↔
      ∀ t : Fin 10, polynomialOfVector (d+1) v ∈ pointIdeal (a t) ^ (c t).toNat := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h t
    apply (mem_ker_jetsAt_iff (a t) (c t).toNat _).mp
    rw [LinearMap.mem_ker]
    funext r
    exact congrFun h ⟨t,r⟩
  · intro h
    funext r
    have hrow := (mem_ker_jetsAt_iff (a r.1) (c r.1).toNat _).mpr (h r.1)
    exact congrFun (LinearMap.mem_ker.mp hrow) r.2

/-- The kernel is the intersection of actual local maximal-ideal vanishing conditions. -/
theorem markedJets_ker_iff_local_order (a : Fin 10 → Fin 2 → F) (d : ℕ)
    (c : Fin 10 → ℤ) (v : Index (d+1) → F) :
    v ∈ LinearMap.ker (markedJets a d c) ↔
      ∀ t : Fin 10, algebraMap (MvPolynomial (Fin 2) F) (pointLocalRing (a t))
          (polynomialOfVector (d+1) v) ∈
        IsLocalRing.maximalIdeal (pointLocalRing (a t)) ^ (c t).toNat := by
  rw [markedJets_ker_iff]
  simp only [mem_pointIdeal_pow_iff,mem_local_maximalIdeal_pow_iff]

/-- Actual finite-dimensional space of polynomial coefficients with the
listed local vanishing orders. No use of nonspeciality or scheme H⁰. -/
theorem markedJets_dimension_lower (a : Fin 10 → Fin 2 → F) (d : ℕ) (c : Fin 10 → ℤ) :
    Nat.choose (d+2) 2 ≤
      Module.finrank F (LinearMap.ker (markedJets a d c)) + clippedJetCount c := by
  have h := (markedJets a d c).finrank_range_add_finrank_ker
  have hle := Submodule.finrank_le (LinearMap.range (markedJets a d c))
  rw [Module.finrank_fintype_fun_eq_card,card_index] at h
  rw [Module.finrank_fintype_fun_eq_card,card_markedRows] at hle
  change _ + _ = Nat.choose (d+2) 2 at h
  omega

end

end PlanarI.V04.PointJet.Triangular
