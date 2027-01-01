import BiranIINativeHirzebruchSectionEuler

/-! Exact numerical Euler characteristic for the actual original
section/fibre line class on F_h. The only supplied intersection
value is the literal printed S²=-h for the actual section S.
No canonical divisor or surface RR/Serre duality premise is used:
the verified actual Chow Euler polynomial gives the formula in ℤ. -/
namespace BiranII.NativeHirzebruchEulerPolynomial
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchIntegralRuling
open BiranII.NativeHirzebruchProjectivity BiranII.NativeHirzebruchCartierSection
open BiranII.NativeHirzebruchFibreEuler BiranII.NativeHirzebruchSectionEuler
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_euler_polynomial
    (k : Type u) [Field k] (h : ℕ)
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k)) (x y : ℤ) :
    let X := nativeHirzebruchSurface k h
    let _ : X.Over (Spec (.of k)) :=
      ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
    let S := nativeHirzebruchSectionClass k h s hs
    let F := nativeHirzebruchFibreClass k h
    Chow.classIntersectionNumber k X S S = -(h:ℤ) →
    2 * LineBundleClass.eulerCharBelow k (S ^ x * F ^ y) 3 =
      (x+1)*(2*y+2-(h:ℤ)*x) := by
  let X := nativeHirzebruchSurface k h
  let _ : X.Over (Spec (.of k)) :=
    ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
  let _ : X.IsProjectiveOver k := actual_native_hirzebruch_projective k h
  let _ : IsIntegral X := (actual_native_hirzebruch_integral_ruling k h).1
  have hGeom := actual_native_hirzebruch_factorial_dimension k h
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := hGeom.1
  have hDim : topologicalKrullDim X ≤ 2 := hGeom.2.le
  let S := nativeHirzebruchSectionClass k h s hs
  let F := nativeHirzebruchFibreClass k h
  change Chow.classIntersectionNumber k X S S = -(h:ℤ) →
    2 * LineBundleClass.eulerCharBelow k (S ^ x * F ^ y) 3 =
      (x+1)*(2*y+2-(h:ℤ)*x)
  intro hSS
  obtain ⟨hSF,hFF,hSneg⟩ := actual_native_hirzebruch_section_fibre_euler k h s hs
  change Chow.classIntersectionNumber k X S F = 1 at hSF
  change Chow.classIntersectionNumber k X F F = 0 at hFF
  change LineBundleClass.eulerCharBelow k S⁻¹ 3 = 0 at hSneg
  have h0 := (actual_native_hirzebruch_fibre_euler_and_higher k h 0).2.1
  have hF := (actual_native_hirzebruch_fibre_euler_and_higher k h 1).2.1
  have hFneg := (actual_native_hirzebruch_fibre_euler_and_higher k h (-1)).2.1
  change LineBundleClass.eulerCharBelow k (F ^ (0:ℤ)) 3 = 0+1 at h0
  change LineBundleClass.eulerCharBelow k (F ^ (1:ℤ)) 3 = 1+1 at hF
  change LineBundleClass.eulerCharBelow k (F ^ (-1:ℤ)) 3 = -1+1 at hFneg
  rw [zpow_zero] at h0
  rw [zpow_one] at hF
  rw [zpow_neg_one] at hFneg
  have hS : LineBundleClass.eulerCharBelow k S 3 = 2-(h:ℤ) := by
    have h := Chow.eulerCharBelow_add_eulerCharBelow_inv k hDim S
    rw [hSneg,h0,hSS] at h
    omega
  have hRR := Chow.two_mul_eulerCharBelow_zpow_mul_zpow k hDim S F x y
  rw [Chow.eulerCharLinearForm_apply,Chow.eulerCharLinearForm_apply] at hRR
  change 2 * LineBundleClass.eulerCharBelow k (S ^ x * F ^ y) 3 =
    2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 +
    x^2 * Chow.classIntersectionNumber k X S S + 2*x*y * Chow.classIntersectionNumber k X S F +
    y^2 * Chow.classIntersectionNumber k X F F +
    x * (LineBundleClass.eulerCharBelow k S 3 - LineBundleClass.eulerCharBelow k S⁻¹ 3) +
    y * (LineBundleClass.eulerCharBelow k F 3 - LineBundleClass.eulerCharBelow k F⁻¹ 3) at hRR
  rw [h0,hSS,hSF,hFF,hS,hSneg,hF,hFneg] at hRR
  calc
    2 * LineBundleClass.eulerCharBelow k (S ^ x * F ^ y) 3 = _ := hRR
    _ = (x+1)*(2*y+2-(h:ℤ)*x) := by ring

end
end BiranII.NativeHirzebruchEulerPolynomial
