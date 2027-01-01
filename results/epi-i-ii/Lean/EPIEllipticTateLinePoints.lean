import EPIEllipticTateLineLinearProduct

/-! On the Tate group a degree-one block has exactly its designated zero. Two such blocks can realize any multiplier while avoiding a given point. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K]


abbrev Point (q : Kˣ) := Kˣ ⧸ Subgroup.zpowers q
abbrev cl (q : Kˣ) := QuotientGroup.mk' (Subgroup.zpowers q)

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem avoid [Infinite (Point q)] (s : Finset (Point q)) : ∃ u, cl q u ∉ s := by
  obtain ⟨x,h⟩ := Infinite.exists_notMem_finset s
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨u,h⟩

theorem single_zero (c u : Kˣ) :
    value hq (by decide) u (single q c) = 0 ↔ cl q c = cl q (-u⁻¹) := by
  rw [value_single,tateTheta_eq_zero_iff q _ hq,← QuotientGroup.eq_one_iff]
  change cl q (-c*u) = 1 ↔ _
  rw [show -c*u = c/(-u⁻¹) from by apply Units.ext; simp [div_eq_mul_inv], map_div,div_eq_one]

theorem block_zero (u v : Kˣ) :
    value hq (by decide) v (single q (-u⁻¹)) = 0 ↔ cl q v = cl q u := by
  rw [value_single,tateTheta_eq_zero_iff q _ hq,← QuotientGroup.eq_one_iff]
  change cl q (- -u⁻¹*v) = 1 ↔ _
  rw [neg_neg,map_mul,map_inv,inv_mul_eq_one,eq_comm]

theorem pair_avoid [Infinite (Point q)] (c u : Kˣ) :
    ∃ b : Kˣ, value hq (by decide) u (single q b) ≠ 0 ∧
      value hq (by decide) u (single q (c/b)) ≠ 0 := by
  classical
  obtain ⟨b,h⟩ := avoid (q:=q) {cl q (-u⁻¹), cl q c / cl q (-u⁻¹)}
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  refine ⟨b,mt (single_zero hq _ _).mp h.1,fun k => h.2 ?_⟩
  have e := (single_zero hq _ _).mp k
  rw [map_div] at e
  rw [← e,div_div_cancel]

end
end EPI.Elliptic.TateLine
