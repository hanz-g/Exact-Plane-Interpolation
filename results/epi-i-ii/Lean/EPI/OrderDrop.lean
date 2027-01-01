import EPI.GenericOrder
import EPI.CriticalTests

/-! Changing the orders and the degree simultaneously, with the actual
projection on the labelled Hasse coefficients. -/
namespace EPI.Orders
open BiranII EPIShared.ActualAtSitesMatrix Module LinearMap
open EPI.PolynomialJet
noncomputable section
set_option autoImplicit false

variable {ι K : Type*} [Field K] {n m : ι → ℕ} (h : n ≤ m)
variable {d e : ℕ} (p : ι → K × K)

def project : Targets K m →ₗ[K] Targets K n where
  toFun f i j := f i (Fin.castLE (h i) j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pad (_h : n ≤ m) (f : Targets K n) : Targets K m :=
  fun i j => if t : j.val < n i then f i ⟨j.val,t⟩ else 0

theorem project_pad (f : Targets K n) : project h (pad h f) = f := by
  funext i j
  change (if t : j.val < n i then f i ⟨j.val,t⟩ else 0) = f i j
  rw [dite_eq_left j.isLt]

theorem project_at (f : Lower K d) :
    project h (atSites m p d f) = atSites n p d f := by
  funext i j k
  change truncatedJet (p i) (m i) d f (Fin.castLE (h i) j) k =
    truncatedJet (p i) (n i) d f j k
  rw [← coefficient_jet,← coefficient_jet]

include h in
theorem lower_onto (le : d ≤ e) (he : Function.Surjective (atSites m p d)) :
    Function.Surjective (atSites n p e) := by
  intro y
  obtain ⟨f,hf⟩ := he (pad h y)
  obtain ⟨g,_,hg⟩ := include_cutoff le n p
  exact ⟨g f,by rw [hg,← project_at h p,hf,project_pad]⟩

include h in
theorem higher_injective (le : e ≤ d) (he : Function.Injective (atSites n p d)) :
    Function.Injective (atSites m p e) := by
  obtain ⟨g,hg,heq⟩ := include_cutoff le n p
  intro f f' hf
  apply hg
  apply he
  rw [heq,heq,← project_at h p,← project_at h p,hf]

variable [Fintype ι]

theorem dim_project :
    finrank K (ker (project (K := K) h)) = jetLength m - jetLength n := by
  have a := (project (K := K) h).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (fun f => ⟨pad h f,project_pad h f⟩),
    finrank_top,target_dimension,target_dimension] at a
  omega

include h in
theorem lower_exact (le : d ≤ e) (he : Function.Surjective (atSites m p d)) :
    planeExact n p e := planeExact_of_surjective (lower_onto h p le he)

include h in
theorem higher_exact (le : e ≤ d) (he : Function.Injective (atSites n p d)) :
    planeExact m p e := by
  have hz := (space_empty m p e).mpr (higher_injective h p le he)
  exact le_antisymm (hz.trans_le (Nat.zero_le _)) (space_lower _ _ _)

def lowerAt [DecidableEq ι] (n : ι → ℕ) (i : ι) (k : ℕ) :=
  fun j => if j = i then k else n j

variable [DecidableEq ι]

omit [Fintype ι] in
theorem lower_le (i : ι) (k : ℕ) (hl : k ≤ n i) : lowerAt n i k ≤ n := by
  intro j
  by_cases e : j = i
  · simpa [lowerAt,e]
  simp [lowerAt,e]

theorem length_drop (n : ι → ℕ) (i : ι) (k : ℕ) :
    jetLength (lowerAt n i k) + tri (n i) = jetLength n + tri k := by
  unfold jetLength
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => tri (n j)) (Finset.mem_univ i)]
  have e : ∑ j ∈ Finset.univ.erase i, tri (lowerAt n i k j) =
      ∑ j ∈ Finset.univ.erase i, tri (n j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [lowerAt,(Finset.mem_erase.mp hj).1]
  rw [e]
  simp [lowerAt,add_comm,add_left_comm]

theorem lower_one (i : ι) (k : ℕ) (hk : n i = k+1)
    (he : Function.Bijective (atSites n p d)) :
    planeDim (lowerAt n i k) p d = k+1 := by
  have ht := lower_exact (lower_le i k (by omega : k ≤ n i)) p le_rfl he.2
  have a := (LinearEquiv.ofBijective _ he).finrank_eq
  rw [lower_dimension,target_dimension] at a
  have b := length_drop n i k
  rw [hk,tri_step] at b
  unfold planeExact at ht
  omega

end
end EPI.Orders
