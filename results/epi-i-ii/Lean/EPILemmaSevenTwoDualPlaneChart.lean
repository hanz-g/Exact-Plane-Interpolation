import EPI.MatchPowerJet
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Actual codimension-one Grassmannian chart of the binary quadratic
space. The first homogeneous dual coordinate is evaluation on Y²,
and the remaining coordinates are evaluation on XY and X². No arbitrary
topology on a family of pencils is used. -/
namespace EPI.Quartet.SplitPencil.DualPlaneChart
open EPIOneMarkedRees EPI.PolynomialJet BiranII
open MvPolynomial Module EPI.Leading EPI.Matching
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]

abbrev S₂ (K : Type*) [Field K] := forms K 2

/-- Normalized dual projective coordinates [1:B:A] on the actual S₂. -/
def row (A B : K) : Module.Dual K (S₂ K) :=
  (chart K 2).constr K ![1, B, A]

theorem row_basis_zero (A B : K) : row A B (chart K 2 0) = 1 := by
  simp [row]

theorem row_basis_one (A B : K) : row A B (chart K 2 1) = B := by
  simp [row]

theorem row_basis_two (A B : K) : row A B (chart K 2 2) = A := by
  simp [row]

def pencil (A B : K) : Submodule K (R K) :=
  (LinearMap.ker (row A B)).map (forms K 2).subtype

theorem row_rank (A B : K) :
    Module.finrank K (LinearMap.ker (row A B)) = 2 ∧
      chart K 2 0 ∉ LinearMap.ker (row A B) := by
  let := forms_finite K 2
  have h : row A B ≠ 0 := by
    intro he
    have h0 := congrArg (fun f : Module.Dual K (S₂ K) => f (chart K 2 0)) he
    rw [row_basis_zero, LinearMap.zero_apply] at h0
    exact one_ne_zero h0
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero h
  rw [forms_rank] at hr
  refine ⟨by omega, ?_⟩
  intro hz
  exact one_ne_zero ((row_basis_zero A B).symm.trans (LinearMap.mem_ker.mp hz))

theorem pencil_rank (A B : K) : Module.finrank K (pencil A B) = 2 := by
  rw [pencil, Submodule.finrank_map_subtype_eq]
  exact (row_rank A B).1

/-- Conversely every actual two-plane of S₂ on the dual chart has one
and only one pair of normalized homogeneous coordinates. -/
theorem chart_coordinates (W : Submodule K (S₂ K)) (hW : Module.finrank K W = 2)
    (h0 : chart K 2 0 ∉ W) :
    ∃! c : K × K, W = LinearMap.ker (row c.1 c.2) := by
  let := forms_finite K 2
  have hdim := W.finrank_quotient_add_finrank
  rw [hW, forms_rank] at hdim
  have hq : Module.finrank K (S₂ K ⧸ W) = Module.finrank K K := by
    rw [Module.finrank_self]
    omega
  let e : (S₂ K ⧸ W) ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ hq
  let g₀ : Module.Dual K (S₂ K) := e.toLinearMap.comp W.mkQ
  have hQZero (x : S₂ K) : W.mkQ x = 0 ↔ x ∈ W := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hEZero : e (0 : S₂ K ⧸ W) = 0 := map_zero e
  have hval : g₀ (chart K 2 0) ≠ 0 := by
    intro hz
    apply h0
    have hz' : e (W.mkQ (chart K 2 0)) = 0 := hz
    exact (hQZero (chart K 2 0)).mp (e.injective (hz'.trans hEZero.symm))
  let g : Module.Dual K (S₂ K) := (g₀ (chart K 2 0))⁻¹ • g₀
  have hg0 : g (chart K 2 0) = 1 := by
    change (g₀ (chart K 2 0))⁻¹ * g₀ (chart K 2 0) = 1
    exact inv_mul_cancel₀ hval
  have hgker : LinearMap.ker g = W := by
    ext x
    rw [LinearMap.mem_ker]
    change (g₀ (chart K 2 0))⁻¹ * g₀ x = 0 ↔ x ∈ W
    rw [mul_eq_zero, or_iff_right (inv_ne_zero hval)]
    change e (W.mkQ x) = 0 ↔ x ∈ W
    constructor
    · intro hz
      exact (hQZero x).mp (e.injective (hz.trans hEZero.symm))
    · intro hx
      exact (congrArg e ((hQZero x).mpr hx)).trans hEZero
  let A := g (chart K 2 2)
  let B := g (chart K 2 1)
  have hgr : g = row A B := by
    apply (chart K 2).ext
    intro i
    fin_cases i
    · exact hg0.trans (row_basis_zero A B).symm
    · exact (row_basis_one A B).symm
    · exact (row_basis_two A B).symm
  have hEq : W = LinearMap.ker (row A B) := hgker.symm.trans (congrArg LinearMap.ker hgr)
  refine ⟨(A,B), hEq, ?_⟩
  intro c hc
  have hker : LinearMap.ker (row c.1 c.2) = LinearMap.ker (row A B) :=
    hc.symm.trans hEq
  have he : row c.1 c.2 = row A B :=
    Module.Dual.eq_of_ker_eq_of_apply_eq (chart K 2 0) hker
      ((row_basis_zero _ _).trans (row_basis_zero _ _).symm)
      (by rw [row_basis_zero]; exact one_ne_zero)
  apply Prod.ext
  · simpa only [row_basis_two] using congrArg (fun f : Module.Dual K (S₂ K) => f (chart K 2 2)) he
  · simpa only [row_basis_one] using congrArg (fun f : Module.Dual K (S₂ K) => f (chart K 2 1)) he

/-- The included square in the actual homogeneous submodule. -/
def square (p : K) : S₂ K :=
  ⟨axis p ^ 2, (axis_hom p).pow 2⟩

/-- The affine chart coordinate equation for intersection with the
conic of squares: A−2Bp+p²=0. -/
theorem row_square (A B p : K) :
    row A B (square p) = A - 2*B*p + p^2 := by
  have he : square p =
      (p^2) • chart K 2 0 + (-2*p) • chart K 2 1 + chart K 2 2 := by
    apply Subtype.ext
    have h0 : (chart K 2 0).val = (X 1 : R K)^2 := by
      simpa [Fin.rev] using chart_value K (0 : Fin 3)
    have h1 : (chart K 2 1).val = (X 0 : R K)*X 1 := by
      simpa [Fin.rev] using chart_value K (1 : Fin 3)
    have h2 : (chart K 2 2).val = (X 0 : R K)^2 := by
      simpa [Fin.rev] using chart_value K (2 : Fin 3)
    change axis p ^ 2 =
      p^2 • (chart K 2 0).val + (-2*p) • (chart K 2 1).val + (chart K 2 2).val
    rw [h0, h1, h2, smul_eq_C_mul, smul_eq_C_mul, axis]
    simp only [map_pow, map_mul, map_neg]
    have htwo : (C (2 : K) : R K) = 2 := by
      simpa only [Nat.cast_ofNat] using (C_eq_natCast (σ := Fin 2) (R := K) 2)
    rw [htwo]
    ring
  rw [he, map_add, map_add, map_smul, map_smul, row_basis_zero,
    row_basis_one, row_basis_two]
  simp only [smul_eq_mul, mul_one]
  ring

theorem square_mem_pencil (A B p : K) (hp : A - 2*B*p + p^2 = 0) :
    axis p ^ 2 ∈ pencil A B := by
  exact ⟨square p, LinearMap.mem_ker.mpr ((row_square A B p).trans hp), rfl⟩

end
end EPI.Quartet.SplitPencil.DualPlaneChart
