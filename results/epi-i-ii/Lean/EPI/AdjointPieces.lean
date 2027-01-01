import EPI.AdjointCover

/-! Images of the strict degree filtration in the coordinate ring of an
affine scheme. A decomposition in homogeneous degree implies stabilization. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable (A : Ideal (R K))

abbrev proj := Ideal.Quotient.mkₐ K A

def piece (n : ℕ) := (cut K n).map (proj A).toLinearMap

instance finite_piece (n : ℕ) : Module.Finite K (piece A n) := by
  unfold piece;infer_instance

theorem mem_piece {p : R K ⧸ A} :
    p ∈ piece A n ↔ ∃ v ∈ cut K n, proj A v = p := Iff.rfl

theorem piece_mono (p : n ≤ k) : piece A n ≤ piece A k :=
  Submodule.map_mono (extend p)

theorem proj_zero : proj A u = 0 ↔ u ∈ A := Ideal.Quotient.eq_zero_iff_mem

theorem pair_mem (a : f ∈ A) (b : g ∈ A) (x : u ∈ pair f g n) : u ∈ A := by
  obtain ⟨v,w,_,_,rfl⟩ := mem_pair.mp x
  exact add_mem (Ideal.mul_mem_right _ _ a) (Ideal.mul_mem_right _ _ b)

theorem stabilize {l : R K} (a : f ∈ A) (b : g ∈ A)
    (h : multiple l (cut K n) ⊔ pair f g (n+1) = cut K (n+1)) :
    piece A n = piece A (n+1) := by
  let F := LinearMap.mulLeft K (proj A l)
  have e : piece A (n+1) ≤ (piece A n).map F := by
    intro p hp
    obtain ⟨v,vp,rfl⟩ := (mem_piece A).mp hp
    rw [← h,Submodule.mem_sup] at vp
    obtain ⟨x,hx,w,hw,rfl⟩ := vp
    obtain ⟨y,hy,rfl⟩ := (mem_multiple ..).mp hx
    refine ⟨proj A y,(mem_piece A).mpr ⟨y,hy,rfl⟩,?_⟩
    rw [map_add,map_mul,(proj_zero _).mpr (pair_mem A a b hw),add_zero]
    rfl
  exact Submodule.eq_of_le_of_finrank_le (piece_mono A (Nat.le_succ _))
    ((Submodule.finrank_mono e).trans (Submodule.finrank_map_le ..))

end
end EPI.Adjoint
