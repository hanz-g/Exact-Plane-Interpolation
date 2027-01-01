import EPI.SeamDimension

/-! Every homogeneous binary form of degree twenty-two lifts to every positive layer. The only ambiguity in the plane representative is a multiple of the sextic. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image

open EPIShared.ActualAtSitesMatrix

variable [CharZero K] [IsAlgClosed K] {F : H 3 K}

def Link (e : FieldOfDefinition →+* K) (n : ℕ)
    (B : sections (site (point e)) (layer (n+1) 1) →ₗ[K] forms K 2 22) :=
  ∀ f, residualRelation (point e) (6*(n+1)+1) 1 (2*(n+1)-1) f.val (B f).val

variable {B : sections (site (point e)) (layer (n+1) 1) →ₗ[K] forms K 2 22}

omit [CharZero K] [IsAlgClosed K] in
theorem links (e : FieldOfDefinition →+* K) (n : ℕ) : ∃ B, Link e n B :=
  residual_linear (d:=6*(n+1)+1) (m:=1) (n:=2*(n+1)-1) (r:=22) e (by omega)

omit [IsAlgClosed K] in
theorem Link.killed (b : Link e n B) (z : Equation (point e) F) :
    LinearMap.ker B ≤ LinearMap.ker (restrictTo (site (point e)) (affine F) (layer (n+1) 1)) := by
  intro f h
  obtain ⟨G,_,r,t⟩ := b f
  rw [LinearMap.mem_ker] at h
  rw [h,Submodule.coe_zero,mul_zero] at t
  change res (affine F) f.val = 0
  rw [res_zero,← r]
  exact map_dvd affine ((z.criterion (opens e) (point_solves e) _).mp t)

theorem Link.exact (b : Link e n B) (z : Equation (point e) F) :
    Function.Surjective B ∧ LinearMap.ker B =
      LinearMap.ker (restrictTo (site (point e)) (affine F) (layer (n+1) 1)) := by
  let := EPI.Leading.forms_finite K 22
  have r := (affine_sextic e z).1.full_exact (layer_nonneg (n+1) 1)
  rw [peel_h0 _ _ (by decide : 1 ≤ 2),dimension,simple_dimension] at r
  unfold Coble.W at r
  have k := B.finrank_range_add_finrank_ker
  have l := (restrictTo (site (point e)) (affine F) (layer (n+1) 1)).finrank_range_add_finrank_ker
  have d := Submodule.finrank_mono (b.killed z)
  have y := (LinearMap.range B).finrank_le
  rw [EPI.Leading.forms_rank] at y
  constructor
  · rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [EPI.Leading.forms_rank]
    omega
  exact Submodule.eq_of_le_of_finrank_le (b.killed z) (by omega)

theorem binary_onto (e : FieldOfDefinition →+* K) (n : ℕ) {p : H 2 K}
    (t : p.IsHomogeneous 22) :
    ∃ f ∈ sections (site (point e)) (layer (n+1) 1),
      residualRelation (point e) (6*(n+1)+1) 1 (2*(n+1)-1) f p := by
  obtain ⟨B,b⟩ := links e n
  obtain ⟨G,z⟩ := sextic (opens e) (point_solves e)
  obtain ⟨f,h⟩ := (b.exact z).1 ⟨p,t⟩
  have k := b f
  rw [h] at k
  exact ⟨_,f.property,k⟩

end
end EPI.Incidence.Coble.Seam
