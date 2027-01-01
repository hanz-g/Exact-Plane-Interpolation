import EPI.FreeRectangle

/-! Restriction to the graph and removal of one graph factor in the
reduced rectangle. Each weight drops by two. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

variable {K : Type*} [Field K] {H P U L : ℕ}
variable {A B D : Contact → K}

abbrev Space (A B D : Contact → K) (H P U L : ℕ) :=
  LinearMap.ker (full A B D H P U L).mulVecLin

theorem member (reg : Regular A) (v : Col H P → K) :
    v ∈ Space A B D H P U L ↔ Weighted A v U ∧ Matched A B D v L := by
  rw [Space,mem_ker,mulVecLin_apply,full_iff reg.sep]

theorem graph_zero (v : Col H P → K) :
    Rect.graph v 0 = (encode v).eval (X^2) := by
  rw [← taylor_encode,taylor_coeff_zero]

theorem swap_L : Bivariate.swap (Direct.L K) = C X - X^2 := by
  rw [Direct.L,map_sub,map_pow,map_pow,Bivariate.swap_X,Bivariate.swap_Y]

theorem div_bound {f : Plane K} (h : Bidegree (H+2) (P+1) (Direct.L K * f)) :
    Bidegree H P f := by
  by_cases z : f = 0
  · simp [z,Bidegree]
  have d : (Bivariate.swap (Direct.L K)).natDegree = 2 := by
    rw [swap_L,natDegree_sub_eq_right_of_natDegree_lt (by simp)]
    simp
  have n : Direct.L K ≠ 0 := X_sub_C_ne_zero _
  rw [bidegree_iff,natDegree_mul n z,show (Direct.L K).natDegree = 1 from
    natDegree_X_sub_C _,map_mul,natDegree_mul
    (Bivariate.swap.injective.ne (show Direct.L K ≠ 0 from n) |>.trans_eq (map_zero _))
    (by simpa using Bivariate.swap.injective.ne z),d] at h
  exact (bidegree_iff _).mpr ⟨by omega,by omega⟩

theorem split (v : Col (H+2) (P+1) → K) (z : Rect.graph v 0 = 0) :
    ∃ w : Col H P → K, encode v = Direct.L K * encode w := by
  have h : Direct.L K ∣ encode v := dvd_iff_isRoot.mpr ((graph_zero v).symm.trans z)
  obtain ⟨f,hf⟩ := h
  have b := encode_bounded v
  rw [hf] at b
  exact ⟨read H P f,by rw [encode_read (div_bound b),hf]⟩

theorem shift (v : Col (H+2) (P+1) → K) (w : Col H P → K)
    (he : encode v = Direct.L K * encode w) (hv : Weighted A v U) :
    Weighted A w (U-2) := by
  intro j
  have a := hv (j+1)
  rw [← taylor_encode,he,taylor_mul,Direct.slide_L,coeff_X_mul,taylor_encode,
    show U-2*(j+1) = U-2-2*j by omega] at a
  exact a

end
end EPI.Roster.Upper
