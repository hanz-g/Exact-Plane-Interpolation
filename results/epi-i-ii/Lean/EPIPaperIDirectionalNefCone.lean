import EPIPaperIOutwardRounding
import EPI.AsymptoticCompact
import EPI.CobleNef

/-! I, Proposition 9.2. Use Part II's existing compact-uniform
asymptoticCone directly. Only its outward rounded test systems enter.
The last conclusion is on the signed integral ten-point lattice. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] {p : ι → K × K}
  {m b : ι → ℕ} {d t : ℕ} {w : ι → ℝ}

open EPI.Quartet.Asymptotic Filter Topology

theorem outward_direction (u : ∀ i, 0 ≤ w i) (s : (∑ i, w i ^ 2) = 1) :
    Tendsto (fun t => unitOrder (realOrders (outward w t))) atTop (𝓝[slice ι] w) := by
  have b : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun t : ℕ => ray t (outward w t)) atTop (𝓝 w) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    apply bounded_change b (tendsto_const_nhds (x:=w i)) 2
    filter_upwards [b.eventually (eventually_gt_atTop 0)] with t a
    change 0 < (t:ℝ) at a
    obtain ⟨l,r⟩ := outward_lt u t i
    change |(outward w t i:ℝ)/t - w i| ≤ 2/(t:ℝ)
    rw [abs_le,← neg_div]
    constructor <;> field_simp <;> linarith
  simpa only [EPI.Quartet.Asymptotic.direction] using (unit_limit (p:=outward w) h b s)

theorem outward_size (u : ∀ i, 0 ≤ w i) (s : (∑ i, w i ^ 2) = 1) (t : ℕ) :
    (t:ℝ) ≤ BiranII.radius (realOrders (outward w t)) := by
  apply le_of_sq_le_sq _ (radius_nonneg _)
  rw [BiranII.radius_sq]
  calc
    _ = ∑ i, ((t:ℝ)*w i)^2 := by simp only [mul_pow,← Finset.mul_sum,s,mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ => pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg _) (u i))
      (show t*w i ≤ realOrders (outward w t) i by
        unfold realOrders; linarith [(outward_lt u t i).1]) _

theorem in_cone {U : Set (ι → ℝ)} {L : Type*} [Field L] (h : asymptoticCone L U)
    (a : w ∈ U) : ∀ᶠ t : ℕ in atTop, genericExact L (outward w t) (t+1) := by
  have z := h.1.1 a
  have u : ∀ i, 0 ≤ w i := fun i => (z.1 i).le
  have s : (∑ i, w i ^ 2) = 1 := (sphere_equiv w).mp z.2
  obtain ⟨O,o,e⟩ := h.1.2
  obtain ⟨C,c,b,k⟩ := exists_mem_nhds_isClosed_subset
    (o.mem_nhds (show w ∈ O from (e ▸ a : w ∈ fullSphere ι ∩ O).2))
  obtain ⟨M,g⟩ := h.2 _ (compact_sphere.inter_right b) (by
    rw [e]; exact Set.inter_subset_inter_right _ k)
  have r := outward_direction u s
  filter_upwards [r.eventually_mem (inter_mem_nhdsWithin _ c),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop M)] with t l j
  refine g _ (fun i => by unfold outward; omega) (le_trans j (outward_size u s t)) ?_ _
  exact ⟨(sphere_equiv _).mpr l.1.1,l.2⟩

theorem positive_of_cone {U : Set (ι → ℝ)} {L : Type*} [Field L] (h : asymptoticCone L U)
    (a : w ∈ U) (v : ∀ n D, planeDim n p D = genericDim n D) :
    positive p w := by
  have z := h.1.1 a
  apply of_outward_exact (fun i => (z.1 i).le) ((sphere_equiv _).mp z.2)
  intro M
  obtain ⟨t,l,y⟩ := ((eventually_ge_atTop M).and (in_cone h a)).exists
  obtain ⟨x,_,b⟩ := generic_witness y
  exact ⟨t,l,le_antisymm ((v _ _).le.trans ((genericDim_le _ x _).trans_eq b))
    (space_lower _ _ _)⟩

open EPI.Incidence.Coble

theorem nef_on_ten {x : Fin 10 → ℝ} {P : Fin 10 → K × K}
    (u : ∀ i, 0 ≤ x i) (a : positive P x) : Nef P (1:ℝ) x := by
  intro A h
  have k := a (ordersOf A) A.1.toNat (PlaneProduct.pos_iff.mpr h.2)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h.1] at k
  rw [pairing,one_mul,sub_nonneg]
  refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (u i)) k
  exact_mod_cast (show A.2 i ≤ (ordersOf A i:ℤ) by unfold ordersOf; omega)

theorem nef_of_asymptotic_cone {U : Set (Fin 10 → ℝ)} {L : Type*} [Field L]
    {x : Fin 10 → ℝ} {P : Fin 10 → K × K} (h : asymptoticCone L U) (a : x ∈ U)
    (v : ∀ n D, planeDim n P D = genericDim n D) : Nef P (1:ℝ) x :=
  nef_on_ten (fun i => ((h.1.1 a).1 i).le) (positive_of_cone h a v)

end
end EPI.Directional
