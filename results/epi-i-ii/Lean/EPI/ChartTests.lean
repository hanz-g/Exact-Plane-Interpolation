import EPI.TenSmall
import EPI.Four
import EPI.BubbleEquiv
import BiranIIPhysicalGluing

/-!
Transfer the certificates to the explicit rational sections and Čech
quotients of BiranII. The surface statement retains the affine, frame,
smoothness, dimension and outer hypotheses of physical_gluing.
-/
namespace EPI.Bubble
open BiranII Module EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
universe u

section Plane
variable {K ι : Type*} [Field K] [CharZero K] (L : Type*) [Field L]
  [Algebra K L] [Algebra (planeRing K) L] [IsScalarTower K (planeRing K) L]
  [IsFractionRing (planeRing K) L] [Fintype ι]

theorem critical_inner {n : ι → ℕ} {q : ι → K × K} {k : ℕ}
    (hq : Function.Injective q) (hn : ∃ i, 0 < n i) (hc : critical (jetLength n) k)
    (lo : planeExact n q k) (up : planeExact n q (k+1)) :
    finrank K (bubbleGlobal L n q (k-1)) = 0 ∧
      Subsingleton (bubbleFirst L n q k) := by
  constructor
  · rw [bubble_global,Nat.sub_add_cancel (critical_positive hn hc)]
    exact lo.trans (Nat.sub_eq_zero_of_le hc.1)
  · exact (bubble_first L n q k hq).mpr ((bubble_coker_iff _ _ _ hc).mpr up)

omit [Fintype ι] in
theorem four_inner :
    let q := atIntegers K Four.z
    finrank K (bubbleGlobal L Four.orders q 3) = 0 ∧
    finrank K (bubbleGlobal L Four.orders q 4) = 3 ∧
    Subsingleton (bubbleFirst L Four.orders q 4) := by
  have g := Four.guide K
  exact ⟨(bubble_global _ _ _ _).trans g.2.1,
    (bubble_global _ _ _ _).trans g.2.2.1,(bubble_first _ _ _ _ g.1).mpr g.2.2.2.1⟩

omit [Fintype ι] in
theorem ten_all (m : ℕ) (hm : m ≤ 12) (D : ℕ) :
    let q := atIntegers K TenSmall.z
    finrank K (bubbleGlobal L (TenSmall.orders m) q D) = tri (D+1) - 10 * tri m ∧
    finrank K (bubbleFirst L (TenSmall.orders m) q D) = 10 * tri m - tri (D+1) := by
  have inj : Function.Injective (atIntegers K TenSmall.z) := Six.original_distinct K
  have h := (exact_iff L _ _ D inj).mp (TenSmall.at_original K m hm _)
  rw [TenSmall.length_eq] at h
  exact h

omit [Fintype ι] in
theorem ten_one_open :
    principalGood fun p : Fin 10 → K × K => Function.Injective p ∧
      ∀ m : ℕ, m ≤ 12 → ∀ D : ℕ,
        finrank K (bubbleGlobal L (TenSmall.orders m) p D) = tri (D+1) - 10 * tri m ∧
        finrank K (bubbleFirst L (TenSmall.orders m) p D) = 10 * tri m - tri (D+1) := by
  obtain ⟨P,hP,he⟩ := TenSmall.one_open K
  refine ⟨P,hP,fun p hp => ⟨(he p hp).1,fun m hm D => ?_⟩⟩
  rw [← TenSmall.length_eq]
  apply (exact_iff L _ _ _ (he p hp).1).mp
  rw [planeExact,TenSmall.length_eq]
  exact ((he p hp).2 m hm D).1

end Plane

section Physical
variable {K A : Type u} {L ι ρ : Type*} [Field K] [CharZero K]
  [CommRing A] [Algebra K A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
  (B : ρ → Type u) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] [∀ j, Algebra.FiniteType K (B j)]
  (v : ρ → L) (hv : ∀ j, v j ≠ 0) [Fintype ι] [Uncountable K] [IsAlgClosed K]
  [Algebra.FiniteType K A] (p : A →ₐ[K] K) (n : ι → ℕ) {k : ℕ}

/-- The inner input now consists only of finite-field tests. In the square
case the implication in the second outer test is vacuous. -/
theorem physical_prime
    (M : Type*) [Field M] [Algebra K M] [Algebra (planeRing K) M]
    [IsScalarTower K (planeRing K) M] [IsFractionRing (planeRing K) M]
    (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)
    (t : framesCompatible (unmodifiedCover K A B v hv) (oldStalks K A B L))
    (h₂ : Subsingleton (cechHTwo (unmodifiedCover K A B v hv) (oldStalks K A B L)))
    (hc : critical (jetLength n) k) (hn : ∃ i, 0 < n i)
    (inner : CriticalPrime n k)
    (ho : exactSpace K (physicalCentre B v hv p k)
      (cechEuler (unmodifiedCover K A B v hv) (oldStalks K A B L) - tri k))
    (ho' : tri k < jetLength n → exactSpace K (physicalCentre B v hv p (k+1))
      (cechEuler (unmodifiedCover K A B v hv) (oldStalks K A B L) - tri (k+1))) :
    principalOn (chartEval (fun z : A →ₐ[K] K => z)) (fun x : ι → A →ₐ[K] K =>
      Function.Injective x ∧ exactSpace K (cechZero (physicalChart B v hv n x))
        (cechEuler (unmodifiedCover K A B v hv) (oldStalks K A B L) - jetLength n)) := by
  obtain ⟨_,⟨q,hq⟩,he⟩ := critical_principal (K := K) hc inner
  obtain ⟨inj,all⟩ := he q hq
  obtain ⟨hi,hb⟩ := critical_inner M inj hn hc (all k) (all (k+1))
  exact physical_gluing B v hv p n M sm dim t h₂ hc hn q inj hi hb ho ho'
end Physical
end
end EPI.Bubble
