import EPIPaperICriticalSequences

/-! I, Proposition 9.1 in the same language as Paper II, Theorem B. Only the upper bounds at
critical degrees on sequences are required. The converse uses exactness on a compact
neighborhood. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble
variable {K L : Type*} [Field K] [Field L] {P : Fin 10 → K × K}
  {m : Fin 10 → ℕ} {d : ℕ} {x w : Fin 10 → ℝ} {r : ℝ} {U : Set (Fin 10 → ℝ)}

theorem cone_of_sequence (K : Type*) [Field K] [CharZero K]
    (u : x ∈ positiveSphere _) (g : sequenceRank x) :
    ∃ U, x ∈ U ∧ asymptoticCone K U ∧ ∃ M, exactThroughout K U M := by
  obtain ⟨r,v,M,f⟩ := uniform_pair g
  let V := {y : Fin 10 → ℝ | ∀ i, 0 < y i} ∩ {y | radius (x-y) < r}
  let S := fullSphere (Fin 10) ∩ V
  have o : sphereOpen S := ⟨fun _ b => ⟨b.2.1,b.1⟩,V,open_pos.inter
    (isOpen_lt (continuous_radius.comp (continuous_const.sub continuous_id)) continuous_const),rfl⟩
  have a : x ∈ S := by
    refine ⟨u.2,u.1,?_⟩
    change radius (x-x) < r
    simpa [radius] using v
  have h : exactThroughout K S M := by
    intro n j b q D
    obtain ⟨k,c⟩ := critical_exists (jetLength n)
    exact generic_all_cutoffs c ((pair_iff ⟨0,j 0⟩ c).mpr (f n j b q.2.2)) (D+1)
  exact ⟨S,a,⟨o,fun _ _ l => ⟨M,fun n j b q => h n j b (l q)⟩⟩,M,h⟩

theorem sequence_of_cone (h : asymptoticCone L U) (a : x ∈ U) :
    sequenceRank x := by
  intro n d j r t _
  obtain ⟨V,o,e⟩ := h.1.2
  rw [e] at a
  obtain ⟨C,c,b,k⟩ := exists_mem_nhds_isClosed_subset (o.mem_nhds a.2)
  obtain ⟨M,g⟩ := h.2 _ (compact_sphere.inter_right b) (by
    rw [e]; exact Set.inter_subset_inter_right _ k)
  filter_upwards [r.eventually (eventually_ge_atTop M), t.eventually_mem c] with l p q
  have y : unitOrder (realOrders (n l)) ∈ positiveSphere _ :=
    normalize_positive fun i => Nat.cast_pos.mpr (j l i)
  obtain ⟨z,_,w⟩ := generic_witness (g _ (j l) p ⟨y.2,q⟩ (d l))
  exact (genericDim_le _ z _).trans_eq w

theorem equal_pos : equalUnit ∈ positiveSphere _ := by
  refine ⟨fun _ => by unfold equalUnit; positivity,?_⟩
  apply (EPI.Quartet.Asymptotic.sphere_equiv equalUnit).mpr
  change (∑ i, equalUnit i ^ 2) = 1
  norm_num [equalUnit,div_pow,Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]

theorem equal_cone_iff (K : Type*) [Field K] [CharZero K] :
    sequenceRank equalUnit ↔ ∃ U, equalUnit ∈ U ∧ asymptoticCone K U := by
  refine ⟨fun g => ?_,fun ⟨_,a,h⟩ => sequence_of_cone h a⟩
  obtain ⟨U,a,h,_⟩ := cone_of_sequence K equal_pos g
  exact ⟨U,a,h⟩

end
end EPI.Directional
