import EPIPaperIActualNativeConormalPowerRatioProduct
import EPIPaperIActualNativeConormalPowerRatioAdd

/-! The actual six labelled pole expressions on the exact primitive section chart.
The coefficient proof uses the native section-restriction square and the same z-frame at each
power; no change of generators or new rational function choice. -/
namespace EPI.NativeConormalRatio
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {D : Scheme.{u}}

private theorem native_ratio_add_scaled_read
    (M : InvertibleSheaf D) (z : Γ(M.obj,⊤)) (n : ℕ) (hn : 0 < n)
    (q r : Γ((M.objTensorPow n).obj,⊤)) (a : Γ(D,⊤))
    (b c : Γ(D,M.obj.nonvanishingLocus z))
    (hq : native_conormal_power_ratio M z n hn q = b)
    (hr : native_conormal_power_ratio M z n hn r = c) :
    native_conormal_power_ratio M z n hn (q + a • r) =
      b + D.presheaf.map (M.obj.nonvanishingLocus z).leTop.op a * c :=
  (actual_native_conormal_power_ratio_add M z n hn q (a • r)).trans
    (congrArg₂ (fun s t : Γ(D,M.obj.nonvanishingLocus z) => s+t) hq
      ((actual_native_conormal_power_ratio_scalar M z n hn a r).trans
        (congrArg (fun t : Γ(D,M.obj.nonvanishingLocus z) =>
          D.presheaf.map (M.obj.nonvanishingLocus z).leTop.op a * t) hr)))

theorem actual_native_conormal_degree_six_polynomial_readback
    (M : InvertibleSheaf D) (z : Γ(M.obj,⊤))
    (x : Γ((M.objTensorPow 2).obj,⊤)) (y : Γ((M.objTensorPow 3).obj,⊤))
    (c : Fin 6 → Γ(D,⊤)) :
    let x₂₂ := native_conormal_power_product M 2 2 x x
    let x₂₃ := native_conormal_power_product M 2 3 x y
    let x₂₂₂ := native_conormal_power_product M 4 2 x₂₂ x
    let b₃ := c 0 • tensorPowSection z 3 + c 1 • tmulRight M.obj x z + c 2 • y
    let b₄ := tmulRight M.obj b₃ z + c 3 • x₂₂
    let b₅ := tmulRight M.obj b₄ z + c 4 • x₂₃
    let b₆ := tmulRight M.obj b₅ z + c 5 • x₂₂₂
    let y₃₃ := native_conormal_power_product M 3 3 y y
    let X := native_conormal_power_ratio M z 2 (by decide) x
    let Y := native_conormal_power_ratio M z 3 (by decide) y
    let C := fun i : Fin 6 => D.presheaf.map (M.obj.nonvanishingLocus z).leTop.op (c i)
    b₆ = y₃₃ →
      Y^2 = C 0 + C 1 * X + C 2 * Y + C 3 * X^2 + C 4 * (X*Y) + C 5 * X^3 := by
  intro x₂₂ x₂₃ x₂₂₂ b₃ b₄ b₅ b₆ y₃₃ X Y C h
  let p₀ := c 0 • tensorPowSection z 3
  let p₁ := tmulRight M.obj x z
  have h₀ : native_conormal_power_ratio M z 3 (by decide) p₀ = C 0 :=
    (actual_native_conormal_power_ratio_scalar M z 3 (by decide) (c 0) (tensorPowSection z 3)).trans
      ((congrArg (fun t : Γ(D,M.obj.nonvanishingLocus z) => C 0 * t)
        (actual_native_conormal_power_ratio_one M z 3 (by decide))).trans (mul_one _))
  have h₁ : native_conormal_power_ratio M z 3 (by decide) p₁ = X :=
    actual_native_conormal_power_ratio_prepend M z 2 (by decide) x
  have h₃a : native_conormal_power_ratio M z 3 (by decide) (p₀ + c 1 • p₁) =
      C 0 + C 1 * X :=
    native_ratio_add_scaled_read M z 3 (by decide) p₀ p₁ (c 1) (C 0) X h₀ h₁
  have h₃ : native_conormal_power_ratio M z 3 (by decide) b₃ =
      C 0 + C 1 * X + C 2 * Y :=
    native_ratio_add_scaled_read M z 3 (by decide) (p₀ + c 1 • p₁) y (c 2)
      (C 0 + C 1 * X) Y h₃a rfl
  have h₂₂ : native_conormal_power_ratio M z 4 (by decide) x₂₂ = X^2 :=
    (actual_native_conormal_power_ratio_product M z 2 2 (by decide) (by decide) x x).trans
      (pow_two X).symm
  have h₄a : native_conormal_power_ratio M z 4 (by decide) (tmulRight M.obj b₃ z) =
      C 0 + C 1 * X + C 2 * Y :=
    (actual_native_conormal_power_ratio_prepend M z 3 (by decide) b₃).trans h₃
  have h₄ : native_conormal_power_ratio M z 4 (by decide) b₄ =
      C 0 + C 1 * X + C 2 * Y + C 3 * X^2 :=
    native_ratio_add_scaled_read M z 4 (by decide) (tmulRight M.obj b₃ z) x₂₂ (c 3)
      (C 0 + C 1 * X + C 2 * Y) (X^2) h₄a h₂₂
  have h₂₃ : native_conormal_power_ratio M z 5 (by decide) x₂₃ = X*Y :=
    actual_native_conormal_power_ratio_product M z 2 3 (by decide) (by decide) x y
  have h₅a : native_conormal_power_ratio M z 5 (by decide) (tmulRight M.obj b₄ z) =
      C 0 + C 1 * X + C 2 * Y + C 3 * X^2 :=
    (actual_native_conormal_power_ratio_prepend M z 4 (by decide) b₄).trans h₄
  have h₅ : native_conormal_power_ratio M z 5 (by decide) b₅ =
      C 0 + C 1 * X + C 2 * Y + C 3 * X^2 + C 4 * (X*Y) :=
    native_ratio_add_scaled_read M z 5 (by decide) (tmulRight M.obj b₄ z) x₂₃ (c 4)
      (C 0 + C 1 * X + C 2 * Y + C 3 * X^2) (X*Y) h₅a h₂₃
  have h₂₂₂ : native_conormal_power_ratio M z 6 (by decide) x₂₂₂ = X^3 :=
    (actual_native_conormal_power_ratio_product M z 4 2 (by decide) (by decide) x₂₂ x).trans
      ((congrArg (fun t : Γ(D,M.obj.nonvanishingLocus z) => t*X) h₂₂).trans (pow_succ X 2).symm)
  have h₆a : native_conormal_power_ratio M z 6 (by decide) (tmulRight M.obj b₅ z) =
      C 0 + C 1 * X + C 2 * Y + C 3 * X^2 + C 4 * (X*Y) :=
    (actual_native_conormal_power_ratio_prepend M z 5 (by decide) b₅).trans h₅
  have h₆ : native_conormal_power_ratio M z 6 (by decide) b₆ =
      C 0 + C 1 * X + C 2 * Y + C 3 * X^2 + C 4 * (X*Y) + C 5 * X^3 :=
    native_ratio_add_scaled_read M z 6 (by decide) (tmulRight M.obj b₅ z) x₂₂₂ (c 5)
      (C 0 + C 1 * X + C 2 * Y + C 3 * X^2 + C 4 * (X*Y)) (X^3) h₆a h₂₂₂
  have h₃₃ : native_conormal_power_ratio M z 6 (by decide) y₃₃ = Y^2 :=
    (actual_native_conormal_power_ratio_product M z 3 3 (by decide) (by decide) y y).trans
      (pow_two Y).symm
  exact h₃₃.symm.trans
    ((congrArg (fun q : Γ((M.objTensorPow 6).obj,⊤) =>
      native_conormal_power_ratio M z 6 (by decide) q) h.symm).trans h₆)

end
end EPI.NativeConormalRatio
