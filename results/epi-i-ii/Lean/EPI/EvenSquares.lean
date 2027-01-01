import EPI.EvenVertices

/-! The split pencil contains both prescribed squares. The two actual
reducible conics suffice, with no extraction of roots in the field. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}


open EPI.Leading EPI.Matching EPI.Polar Filter Conic
namespace SplitPencil
variable {p r k x y z t l n : K} {v : Diagram}

theorem Side.square (u : Side p r k x l a b) (w : Side p r k (-x) n c d)
    (hl : l ≠ 0) (hn : n ≠ 0) :
    top 2 (eqn a b * eqn c d) = (l*n) •
      (second p r k ^ 2 - C (x^2) * axis p ^ 2) ∧ l*n ≠ 0 := by
  refine ⟨?_,mul_ne_zero hl hn⟩
  change top (1+1) _ = _
  rw [top_mul (degree_le ..) (degree_le ..),u.leading,w.leading,
    smul_eq_C_mul,map_mul,map_neg,map_pow]
  ring

def Squares (p r k : K) (a b c d : K × K) : Prop :=
  axis p ^ 2 ∈ W a b c d ∧ second p r k ^ 2 ∈ W a b c d

theorem squares_of_edges (u : Side p r k x l a b) (w : Side p r k (-x) n c d)
    {i j : K} (e : Side p r k y i a c) (f : Side p r k (-y) j b d)
    (hl : l ≠ 0) (hn : n ≠ 0) (hi : i ≠ 0) (hj : j ≠ 0) (h : x^2 ≠ y^2) :
    Squares p r k a b c d := by
  have hx : top 2 (P a b c d) ∈ W a b c d := by
    rw [W,mem_symbol]
    exact ⟨_,(totalDegree_mul ..).trans (Nat.add_le_add (degree_le ..) (degree_le ..)),
      fits_iff.mp (P_fits a b c d),rfl⟩
  have hy : top 2 (Q a b c d) ∈ W a b c d := by
    rw [W,mem_symbol]
    exact ⟨_,Q_le a b c d,fits_iff.mp (Q_fits a b c d),rfl⟩
  obtain ⟨a₁,a₂⟩ := u.square w hl hn
  obtain ⟨b₁,b₂⟩ := e.square f hi hj
  rw [P,a₁,Submodule.smul_mem_iff _ a₂] at hx
  rw [Q,b₁,Submodule.smul_mem_iff _ b₂] at hy
  have z : axis p ^ 2 ∈ W a b c d := by
    apply (Submodule.smul_mem_iff _ (sub_ne_zero.mpr h)).mp
    rw [smul_eq_C_mul,map_sub,sub_mul]
    exact (show C (x^2)*axis p^2 - C (y^2)*axis p^2 =
      (second p r k ^ 2 - C (y^2)*axis p^2) - (second p r k ^ 2 - C (x^2)*axis p^2)
        from by ring) ▸ sub_mem hy hx
  refine ⟨z,?_⟩
  have q := add_mem hx ((W a b c d).smul_mem (x^2) z)
  rwa [smul_eq_C_mul,sub_add_cancel] at q


theorem Valid.squares (u : Valid x y z) (p r k : K) :
    Squares p r k 0 (vertex p r k x y z) (vertex p r k y x z) (vertex p r k z x y) := by
  have e : Side p r k (-y) (x-z) (vertex p r k x y z) (vertex p r k z x y) := by
    rw [swap p r k z]
    exact cross p r k y x z
  have h : x^2 ≠ y^2 := by
    rw [← sub_ne_zero, sq_sub_sq]
    exact mul_ne_zero u.sumXY (sub_ne_zero.mpr u.xy)
  exact squares_of_edges (spoke ..) (cross ..) (spoke ..) e
    u.sumYZ (sub_ne_zero.mpr u.yz) u.sumXZ (sub_ne_zero.mpr u.xz) h

theorem Valid.reflect (u : Valid x y z) : Valid x y (-z) where
  xy := u.xy
  xz := fun e => u.sumXZ (by rw [e,neg_add_cancel])
  yz := fun e => u.sumYZ (by rw [e,neg_add_cancel])
  sumXY := u.sumXY
  sumXZ := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr u.xz
  sumYZ := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr u.yz

end SplitPencil

end
end EPI.Quartet
