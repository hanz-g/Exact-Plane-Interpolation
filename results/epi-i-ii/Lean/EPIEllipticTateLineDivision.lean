import EPIEllipticTateLineDivisionStep
import TauCeti.Analysis.Normed.Field.ZPowers

/-! An elementary division theorem for Tate theta sections. Discard any finite number of orbits and all remaining values still determine the sequence, without an analytic continuation theorem. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K]


omit [CompleteSpace K] in
theorem infinite_point (hq : ‖(q : K)‖ < 1) : Infinite (Point q) :=
  Set.infinite_univ_iff.mp ((infinite_range_sq_quotient_zpowers q hq).mono (Set.subset_univ _))

theorem separates (hd : 0 < d) (c : Kˣ) : Separates hq hd c := by
  let _ := infinite_point hq
  induction d, hd using Nat.le_induction generalizing c with
  | base => exact separates_one hq c
  | succ i h ih => exact separates_succ hq h ih c

theorem unique (hd : 0 < d) {f g : Space q c d} (s : Finset (Point q))
    (h : ∀ u, cl q u ∉ s → value hq hd u f = value hq hd u g) : f = g := by
  apply sub_eq_zero.mp
  apply separates hq hd c s
  intro x v
  rw [map_sub,h x v,sub_self]

theorem divide (hd : 0 < d) (c u : Kˣ) (f : Space q (c * -u⁻¹) (d+1)) :
    value hq (by omega) u f = 0 ↔
      ∃! g : Space q c d, product g (single q (-u⁻¹)) = f := by
  let _ := infinite_point hq
  rw [← mem_ker,← range_times hq hd (separates hq hd c) u]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g,rfl,fun _ e => times_injective hq hd (separates hq hd c) u e⟩
  rintro ⟨g,e,_⟩
  exact ⟨g,e⟩

end
end EPI.Elliptic.TateLine
