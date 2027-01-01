import EPI.SeamSaturationClosure

/-! An exact order gives a nonzero tangent cone in each exceptional coordinate, over any infinite field. -/
namespace EPI.Incidence.Coble.Saturation
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Bridge EPI.Leading

variable {K : Type u} [Field K] {m : ℕ}

theorem detect [Infinite K] {σ : Type*} {F : MvPolynomial σ K}
    (d : F.IsHomogeneous m) (i : σ) (w : ∀ x : σ → K, x i = 1 → MvPolynomial.eval x F = 0) :
    F = 0 := by
  have z : X i * F = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,eval_X,map_zero]
    by_cases h : x i = 0
    · rw [h,zero_mul]
    have a := w ((x i)⁻¹ • x) (inv_mul_cancel₀ h)
    rw [d.eval_smul] at a
    rw [(mul_eq_zero.mp a).resolve_left (pow_ne_zero _ (inv_ne_zero h)),mul_zero]
  exact (mul_eq_zero.mp z).resolve_left (X_ne_zero i)

theorem slice_ne [Infinite K] {q : Bin K} (d : q.IsHomogeneous m) (v : q ≠ 0)
    (i : Fin 2) : PlaneBlowup.restrict i 1 q ≠ 0 := by
  intro h
  apply v
  apply detect d i
  intro x a
  have p : fixed i 1 (x i.rev) = x := by
    funext k
    fin_cases i <;> fin_cases k <;> simp [PlaneBlowup.fixed] <;> exact a.symm
  have r := restrict_value i 1 (fun _ => x i.rev) q
  rw [p,h,map_zero] at r
  exact r.symm

theorem primitive [Infinite K] {p : K × K} {q : Bin K} (t : ExactOrder p q m)
    (i : Fin 2) : ¬ X 0 ∣ strict p i m q := by
  intro h
  have v := map_dvd (PlaneBlowup.restrict 0 0) h
  rw [restrict_X,ite_eq_left rfl,map_zero,zero_dvd_iff,restrict_strict i t.1] at v
  exact slice_ne (homogeneousComponent_isHomogeneous _ _) t.initial i v

end
end EPI.Incidence.Coble.Saturation
