import EPIEllipticTateLineFreeEvaluation

/-! A zero of a theta block cuts out a hyperplane in the next degree. The proof works for any finite list of omitted Tate orbits. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K]

variable [Infinite (Point q)]


def Separates (hq : ‖(q : K)‖ < 1) (hd : 0 < d) (c : Kˣ) :=
  ∀ (s : Finset (Point q)) (f : Space q c d),
    (∀ u, cl q u ∉ s → value hq hd u f = 0) → f = 0

theorem separates_one (c : Kˣ) : Separates hq (d:=1) (by decide) c := by
  classical
  intro s f h
  obtain ⟨u,o⟩ := avoid (q:=q) (insert (cl q (-c⁻¹)) s)
  rw [Finset.mem_insert,not_or] at o
  have v : value hq (by decide) u (single q c) ≠ 0 := by
    have p := mt (block_zero hq (-c⁻¹) u).mp o.1
    rwa [show -(-c⁻¹)⁻¹ = c by apply Units.ext; simp] at p
  have j : Function.Injective (value (c:=c) (d:=1) hq (by decide) u) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_tateThetaCoefficients q c 1 (by decide)).trans (finrank_self K).symm)).mpr
    intro x
    exact ⟨(x / value hq (by decide) u (single q c)) • single q c,
      by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ v]⟩
  exact j ((h u o.2).trans (map_zero _).symm)

omit [Infinite (Point q)] in
theorem times_injective (hd : 0 < d) (v : Separates hq hd c) (u : Kˣ) :
    Function.Injective (times (b:=c) hq hd (by decide) (single q (-u⁻¹))) := by
  classical
  rw [← ker_eq_bot,ker_eq_bot']
  intro f h
  apply v {cl q u}
  intro x hx
  have z := congrArg (value hq (by omega) x) h
  rw [map_zero] at z
  refine (mul_eq_zero.mp ((value_product hq hd (by decide) f (single q (-u⁻¹)) x).symm.trans z)).resolve_right ?_
  exact mt (block_zero hq u x).mp (by simpa using hx)

end
end EPI.Elliptic.TateLine
