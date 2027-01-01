import EPI.ActiveBlocks

/-! Exactness of an outer corner suffices for its inequality. Thus prime
tests only at unions of *active* blocks suffice for replacement. -/
namespace EPI.Blocks
open BiranII EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
  {J : ι → Type*} [∀ i, Fintype (J i)]
  (b : ι → τ) (k : ι → ℕ) (n : ∀ i, J i → ℕ) (d : ℕ)

theorem corner_mass (hk : ∀ i, critical (jetLength (n i)) (k i)) (I : Finset ι) :
    (∑ i, (jetLength (n i) : ℤ)) ≤ (jetLength (raised k I) : ℤ) +
      ∑ i ∈ Finset.univ \ I, ((jetLength (n i) : ℤ) - tri (k i)) := by
  have e := Finset.sum_sdiff (f := fun i => (jetLength (n i) : ℤ)) (Finset.subset_univ I)
  have f := Finset.sum_sdiff (f := fun i => (tri (raised k I i) : ℤ)) (Finset.subset_univ I)
  have l : (∑ i ∈ I, (jetLength (n i) : ℤ)) ≤ ∑ i ∈ I, (tri (raised k I i) : ℤ) := by
    apply Finset.sum_le_sum
    intro i hi
    simpa only [raised,hi,↓reduceIte] using Int.ofNat_le.mpr (hk i).2.le
  have r : (∑ i ∈ Finset.univ \ I, (tri (raised k I i) : ℤ)) =
      ∑ i ∈ Finset.univ \ I, (tri (k i) : ℤ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [raised,(Finset.mem_sdiff.mp hi).2]
  rw [jetLength,Nat.cast_sum,Finset.sum_sub_distrib]
  omega

theorem prime_corner (hk : ∀ i, critical (jetLength (n i)) (k i)) (I : Finset ι)
    (h : PrimeTest (raised k I) d) : faceDim k d I ≤ bound k n d I := by
  have he := corner_mass k n hk I
  have hpos : 0 ≤ ∑ i ∈ Finset.univ \ I, ((jetLength (n i) : ℤ) - tri (k i)) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Int.ofNat_le.mpr (hk i).1)
  rw [faceDim,bound,(genericDim_eq_iff _ _).mpr h]
  omega

theorem prime_blocks (K : Type*) [Field K] [CharZero K]
    (hk : ∀ i, critical (jetLength (n i)) (k i))
    (hinner : ∀ i, CriticalPrime (n i) (k i))
    (hl : ∀ i j, b i = b j → jetLength (n i) = jetLength (n j))
    (ho : ∀ s ⊆ active b k n, PrimeTest (raised k (lift b s)) d) :
    genericExact K (allOrders n) d :=
  plane_blocks b k n d K hk hinner hl ((active_only b k n d hk).mpr
    fun s hs => prime_corner k n d hk _ (ho s hs))

theorem zero_blocks (K : Type*) [Field K] [CharZero K]
    (hz : ∀ i, jetLength (n i) = tri (k i))
    (hinner : ∀ i, PrimeTest (n i) (k i))
    (ho : genericExact K k d) :
    genericExact K (allOrders n) d := by
  have hk (i) : critical (jetLength (n i)) (k i) := by
    rw [hz,critical,tri_step]
    omega
  have none : active id k n = ∅ := by
    ext i
    simp [mem_active,hz]
  apply prime_blocks id k n d K hk (fun i => ⟨hinner i,fun h => by
    have := hz i
    omega⟩) (by intro i j e;rw [show i = j from e])
  rw [none]
  intro s hs
  have e : raised k (lift id s) = k := by
    funext i
    simp [raised,mem_lift,Finset.subset_empty.mp hs]
  rw [e]
  exact (genericExact_iff_primeTest _ _).mp ho

end
end EPI.Blocks
