import BiranIIOriginalTauLocalizedMarkTransport
import BiranIIOriginalTauOrderedMarkedShrinking
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel

/-! A finite supplied ordered roster separates on one common actual
parameter localization. The subsequent center of the paper is not assumed. -/
namespace BiranII.OriginalTauLocalizedOrderedCenter

open scoped BigOperators
open BiranII.OriginalPhysicalTauParameter BiranII.OriginalTauLocalizedMarkedKernel
open BiranII.OriginalTauLocalizedMarkTransport BiranII.OriginalTauOrderedMarkedShrinking

set_option autoImplicit false

noncomputable section
universe u v w
variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0)
variable {ι : Type v} (q : ι → Fin 2 → R)

local notation "I" => fun (D : R) (i : ι) => RingHom.ker (actualLocalizedTauMarkEval τ hτ D (q i))
local notation "I₀" => fun (D : R) (i : ι) => RingHom.ker (actualLocalizedClosedTauMarkEval τ hτ D (q i))

theorem actual_localized_tau_mark_kernels_coprime (D : R) (i j : ι) (a : Fin 2)
    (hd : (q i a - q j a) ∣ D) : IsCoprime (I D i) (I D j) := by
  let A := firstDNCActualTauChart τ hτ
  let c : R →+* A := originalActualTauParameterCoeff τ hτ
  let L := actualTauLocalizedRing τ hτ D
  let l : A →+* L := algebraMap A L
  let z : A := firstDNCActualRatio τ hτ a
  let J : Ideal L := I D i ⊔ I D j
  have member (m : ι) : l (z - c (q m a)) ∈ I D m := by
    apply RingHom.mem_ker.mpr
    have hraw : firstDNCMarkedTauChartEval τ hτ (q m) (z - c (q m a)) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr ((firstDNCMarkedTauChartEval_ratio τ hτ (q m) a).trans
        (firstDNCMarkedTauChartEval_coeff τ hτ (q m) (q m a)).symm)
    exact (actual_localized_tau_mark_on_base τ hτ D (q m) (z - c (q m a))).trans
      ((congrArg (algebraMap R (Localization.Away D)) hraw).trans (map_zero _))
  have hleft : l (z - c (q i a)) ∈ J := (show I D i ≤ J from le_sup_left) (member i)
  have hright : l (z - c (q j a)) ∈ J := (show I D j ≤ J from le_sup_right) (member j)
  have hrawdiff : (z - c (q j a)) - (z - c (q i a)) = c (q i a - q j a) := by
    rw [map_sub]
    abel
  have hdiff : l (z - c (q j a)) - l (z - c (q i a)) = l (c (q i a - q j a)) :=
    (map_sub l _ _).symm.trans (congrArg l hrawdiff)
  have hm : l (c (q i a - q j a)) ∈ J := by
    rw [← hdiff]
    exact J.sub_mem hright hleft
  have hu : IsUnit (l (c (q i a - q j a))) :=
    IsLocalization.Away.isUnit_of_dvd (S := L) (c D) (map_dvd c hd)
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have hmem : v * l (c (q i a - q j a)) ∈ J := Ideal.mul_mem_left J v hm
  have hone : v * l (c (q i a - q j a)) = 1 := (mul_comm _ _).trans hv
  exact Ideal.isCoprime_iff_sup_eq.mpr ((Ideal.eq_top_iff_one J).mpr (hone ▸ hmem))

theorem actual_localized_closed_tau_mark_kernels_coprime (D : R) (i j : ι) (a : Fin 2)
    (hd : (q i a - q j a) ∣ D) : IsCoprime (I₀ D i) (I₀ D j) := by
  let kD := actualLocalizedTauPhysicalCut τ hτ D
  have h : IsCoprime ((I D i).map kD) ((I D j).map kD) :=
    (actual_localized_tau_mark_kernels_coprime τ hτ q D i j a hd).map (Ideal.mapHom kD)
  rw [actual_localized_tau_mark_kernel_map_cut τ hτ D (q i),
    actual_localized_tau_mark_kernel_map_cut τ hτ D (q j)] at h
  exact h

theorem actual_localized_tau_roster_both_center_products (D : R) (s : Finset ι)
    (h : (s : Set ι).Pairwise fun i j => ∃ a : Fin 2, (q i a - q j a) ∣ D) :
    ((⨅ i ∈ s, I D i) = ∏ i ∈ s, I D i) ∧
      ((⨅ i ∈ s, I₀ D i) = ∏ i ∈ s, I₀ D i) := by
  constructor
  · symm
    apply Ideal.prod_eq_iInf_of_pairwise_isCoprime
    intro i hi j hj hij
    obtain ⟨a, ha⟩ := h hi hj hij
    exact actual_localized_tau_mark_kernels_coprime τ hτ q D i j a ha
  · symm
    apply Ideal.prod_eq_iInf_of_pairwise_isCoprime
    intro i hi j hj hij
    obtain ⟨a, ha⟩ := h hi hj hij
    exact actual_localized_closed_tau_mark_kernels_coprime τ hτ q D i j a ha

theorem actual_tau_residue_distinct_roster_shrink_center {K : Type w} [Field K] [Fintype ι]
    (ρ : R →+* K)
    (h : Pairwise fun i j => ∃ a : Fin 2, ρ (q i a) ≠ ρ (q j a)) :
    ∃ D : R, ρ D ≠ 0 ∧
      (∃ ρD : Localization.Away D →+* K, ρD.comp (algebraMap R (Localization.Away D)) = ρ) ∧
      Pairwise (fun i j => IsCoprime (I D i) (I D j)) ∧
      Pairwise (fun i j => IsCoprime (I₀ D i) (I₀ D j)) ∧
      ((⨅ i : ι, I D i) = ∏ i : ι, I D i) ∧
      ((⨅ i : ι, I₀ D i) = ∏ i : ι, I₀ D i) ∧
      ((⨅ i : ι, I D i).map (actualLocalizedTauPhysicalCut τ hτ D) = ⨅ i : ι, I₀ D i) := by
  obtain ⟨D, hD, sep⟩ := residue_distinct_roster_common_denominator q ρ h
  have hu : IsUnit (ρ D) := isUnit_iff_ne_zero.mpr hD
  have pp : Pairwise (fun i j => IsCoprime (I D i) (I D j)) := by
    intro i j hij
    obtain ⟨a, ha⟩ := sep hij
    exact actual_localized_tau_mark_kernels_coprime τ hτ q D i j a ha
  have pp₀ : Pairwise (fun i j => IsCoprime (I₀ D i) (I₀ D j)) := by
    intro i j hij
    obtain ⟨a, ha⟩ := sep hij
    exact actual_localized_closed_tau_mark_kernels_coprime τ hτ q D i j a ha
  have sep_all : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
      (fun i j => ∃ a : Fin 2, (q i a - q j a) ∣ D) := by
    intro i _ j _ hij
    exact sep hij
  have id := actual_localized_tau_roster_both_center_products τ hτ q D Finset.univ sep_all
  have e : (⨅ i : ι, I D i) = ∏ i : ι, I D i := by simpa only [Finset.mem_univ, iInf_pos] using id.1
  have e₀ : (⨅ i : ι, I₀ D i) = ∏ i : ι, I₀ D i := by simpa only [Finset.mem_univ, iInf_pos] using id.2
  refine ⟨D, hD, ⟨IsLocalization.Away.lift D hu, IsLocalization.Away.lift_comp D hu⟩,
    pp, pp₀, e, e₀, ?_⟩
  rw [e, e₀]
  exact actual_localized_tau_mark_product_map_cut τ hτ D Finset.univ q

end
end BiranII.OriginalTauLocalizedOrderedCenter
