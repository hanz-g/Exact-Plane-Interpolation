import EPI.AdjointRank

/-! Below the complementary cutoff every annihilating polynomial is a
multiple of the fixed minimal curve, including in the equality case. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable (φ : R K →ₗ[K] K)

theorem minimal_exists (t : ∃ g ∈ radical φ, g ≠ 0) : ∃ f, Minimal φ f := by
  classical
  let P (i : ℕ) := ∃ g ∈ radical φ, g ≠ 0 ∧ g.totalDegree = i
  obtain ⟨g,h,e⟩ := t
  have a : ∃ i, P i := ⟨_,g,h,e,rfl⟩
  obtain ⟨f,w,b,c⟩ := Nat.find_spec a
  exact ⟨f,w,b,fun z r u => c.trans_le (Nat.find_min' a (show P z.totalDegree from
    ⟨z,r,u,rfl⟩))⟩

theorem minimal_full (h : Minimal φ f) (t : k ≤ f.totalDegree) :
    finrank K (piece (radical φ) k) = tri k := by
  have a : sections (radical φ) k = ⊥ := by
    apply eq_bot_iff.mpr
    intro g c
    rw [Submodule.mem_bot]
    obtain ⟨j,p⟩ := (mem_sections ..).mp c
    by_contra l
    exact ((pos_cut l).mp j).not_ge (t.trans (h.2.2 g p l))
  have y := piece_dim (radical φ) k
  rw [a,finrank_bot,add_zero] at y
  exact y

set_option maxHeartbeats 600000 in
theorem minimal_divides [Infinite K] (h : Minimal φ f) (w : ZeroBelow φ n)
    (a : g ∈ radical φ) (t : f.totalDegree + g.totalDegree ≤ n + 1) :
    f ∣ g := by
  by_cases z : g = 0
  · rw [z];exact dvd_zero _
  obtain ⟨u,e,⟨v,rfl⟩,c⟩ := common_factor φ w h.1 a h.2.1 z t
  obtain ⟨l,b⟩ := (mul_ne_zero_iff.mp h.2.1)
  have j := h.2.2 u e l
  rw [totalDegree_mul_of_isDomain l b] at j
  have l' : v ∣ 1 := (constant_unit b (by omega)).dvd
  have r := mul_dvd_mul_left u l'
  rw [mul_one] at r
  exact dvd_trans r c

theorem minimal_piece [Infinite K] (h : Minimal φ f) (w : ZeroBelow φ n)
    (t : f.totalDegree+k ≤ n+2) :
    finrank K (piece (radical φ) k) + tri (k-f.totalDegree) = tri k := by
  have a : sections (radical φ) k = multiples f k := by
    ext g
    rw [mem_sections,mem_multiples h.2.1]
    refine and_congr_right fun j => ?_
    constructor
    · intro b
      rcases mem_cut.mp j with rfl|x
      · exact dvd_zero _
      exact minimal_divides φ h w b (by omega)
    exact fun b => Ideal.mem_of_dvd _ b h.1
  have x := piece_dim (radical φ) k
  rw [a,multi_size h.2.1] at x
  exact x

end
end EPI.Adjoint
