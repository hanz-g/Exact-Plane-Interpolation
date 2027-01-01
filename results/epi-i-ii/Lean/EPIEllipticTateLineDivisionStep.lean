import EPIEllipticTateLineHyperplane

/-! Multiples of the block at u have codimension one, hence are exactly those coefficient families whose sum vanishes at u. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K]

variable [Infinite (Point q)]


theorem range_times (hd : 0 < d) (v : Separates hq hd c) (u : Kˣ) :
    LinearMap.range (times (b:=c) hq hd (by decide) (single q (-u⁻¹))) =
      ker (value (c:=c * -u⁻¹) (d:=d+1) hq (by omega) u) := by
  have : NeZero d := ⟨hd.ne'⟩
  apply Submodule.eq_of_le_of_finrank_le
  · rintro y ⟨f,rfl⟩
    apply mem_ker.mpr
    exact (value_product hq hd (by decide) f _ u).trans
      (by rw [(block_zero hq u u).mpr rfl,mul_zero])
  rw [finrank_range_of_inj (times_injective hq hd v u),
    finrank_tateThetaCoefficients _ _ _ hd]
  have w := (value (c:=c * -u⁻¹) (d:=d+1) hq (by omega) u).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (evaluation_onto hq _ _ (by omega)),finrank_top,finrank_self,
    finrank_tateThetaCoefficients _ _ _ (by omega)] at w
  omega

theorem separates_succ (hd : 0 < d) (v : ∀ c, Separates hq hd c) (c : Kˣ) :
    Separates hq (d:=d+1) (by omega) c := by
  classical
  intro s
  obtain ⟨u,o⟩ := avoid s
  rw [show c = c/(-u⁻¹)*(-u⁻¹) by rw [div_mul_cancel]]
  intro f h
  have t := mem_ker.mpr (h u o)
  rw [← range_times hq hd (v _) u] at t
  obtain ⟨g,rfl⟩ := t
  suffices g = 0 by rw [this,map_zero]
  apply v _ (insert (cl q u) s)
  intro x hx
  rw [Finset.mem_insert,not_or] at hx
  exact (mul_eq_zero.mp ((value_product hq hd (by decide) g (single q (-u⁻¹)) x).symm.trans
    (h x hx.2))).resolve_right (mt (block_zero hq u x).mp hx.1)

end
end EPI.Elliptic.TateLine
