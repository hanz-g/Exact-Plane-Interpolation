import EPI.SexticRestriction

/-! Every nonempty slice at a fixed sextic exponent has independent
restrictions. This is proved over any characteristic-zero field. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {d k : ℕ} {K : Type*} [Field K] [CharZero K]

def slice (d k : ℕ) := Finset.univ.filter (fun a : BasisIndex d => power a = k)

theorem in_slice (a : BasisIndex d) : a ∈ slice d k ↔ power a = k :=
  by simp [slice]

def sliceSum (c : K) (v : BasisIndex d → K) (k : ℕ) :=
  ∑ a ∈ slice d k, C (v a) * tr c a

theorem sliceSum_ne (c : K) (v : BasisIndex d → K) (a : BasisIndex d) (ha : v a ≠ 0) :
    sliceSum c v (power a) ≠ 0 := by
  classical
  let s := (slice d (power a)).filter (fun b => v b ≠ 0)
  have mem : a ∈ s := Finset.mem_filter.mpr ⟨(in_slice a).mpr rfl,ha⟩
  obtain ⟨b,hb,max⟩ := s.exists_max_image score ⟨a,mem⟩
  obtain ⟨hb,n⟩ := Finset.mem_filter.mp hb
  intro e
  have z := congrArg (fun p => (taylor c p).coeff (pivot b)) e
  simp only [sliceSum,map_sum,taylor_mul,taylor_C,translate_tr,finsetSum_coeff,
    coeff_C_mul,map_zero,coeff_zero] at z
  rw [Finset.sum_eq_single b] at z
  · exact (mul_ne_zero n (pivot_ne _)) z
  · intro j hj nj
    by_cases h : v j = 0
    · rw [h,zero_mul]
    have g := max j (Finset.mem_filter.mpr ⟨hj,h⟩)
    have p := ((in_slice b).mp hb).trans ((in_slice j).mp hj).symm
    rw [pivot_other p g nj,mul_zero]
  exact fun h => False.elim (h hb)

omit [CharZero K] in
theorem top_slice {v : BasisIndex d → K} (hv : v ≠ 0) :
    ∃ a, v a ≠ 0 ∧ ∀ b, v b ≠ 0 → power b ≤ power a := by
  classical
  let s := Finset.univ.filter (fun a => v a ≠ 0)
  have ex : s.Nonempty := by
    by_contra h
    apply hv
    funext a
    by_contra n
    exact h ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
  obtain ⟨a,ha,g⟩ := s.exists_max_image power ex
  exact ⟨a,(Finset.mem_filter.mp ha).2, fun b n => g b (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,n⟩)⟩

end
end EPI.Roster.Direct
