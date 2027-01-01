import BiranIIActualOriginalTotalTransformPairingRR
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

/-! The exact original shifted-adjoint total-transform coordinate
class has positive square on the actual native primitive tower
basis at the printed upper degree threshold. This part does not
depend on proving total H nef or on any vanishing theorem. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_marked_tower_shifted_adjoint_positive_square
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)}
    {n : ℕ} {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (_hRoster : OriginalMarkedTotalTransformRoster k T H E)
    (hBasis : OriginalTotalTransformBasisInput k π n H E)
    (a : Fin n → ℕ) (d : ℕ) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    let b : Fin n → ℤ := fun i => (a i : ℤ)+1
    let R₁ := Real.sqrt (∑ i, (b i : ℝ)^2)
    let C : LineBundleClass X := H^((d : ℤ)+3) * ∏ i, E i ^ (-b i)
    ⌊R₁⌋-2 ≤ (d : ℤ) →
      classIntersectionNumber k X C C = ((d : ℤ)+3)^2 - ∑ i, (b i)^2 ∧
      0 < classIntersectionNumber k X C C := by
  intro overX b R₁ C hFloor
  let _ : X.Over (Spec (.of k)) := overX
  have hPair := (actual_original_total_transform_pairing_rr π H E hBasis).2.1
    ((d : ℤ)+3) ((d : ℤ)+3) b b
  have hEq : classIntersectionNumber k X C C = ((d : ℤ)+3)^2 - ∑ i, (b i)^2 := by
    simpa only [pow_two] using hPair
  refine ⟨hEq,?_⟩
  have hRnonneg : 0 ≤ R₁ := Real.sqrt_nonneg _
  have hRlt : R₁ < (d : ℝ)+3 := by
    have h₀ := Int.lt_floor_add_one R₁
    have h₁ : ⌊R₁⌋+1 ≤ (d : ℤ)+3 := by omega
    have h₂ : (⌊R₁⌋ : ℝ)+1 ≤ (d : ℝ)+3 := by exact_mod_cast h₁
    linarith only [h₀,h₂]
  have hRadiusSq : R₁^2 = ∑ i, (b i : ℝ)^2 := Real.sq_sqrt (by positivity)
  have hReal := congrArg (fun z : ℤ => (z : ℝ)) hEq
  push_cast at hReal
  have hp : 0 < ((d : ℝ)+3-R₁)*((d : ℝ)+3+R₁) :=
    mul_pos (sub_pos.mpr hRlt) (add_pos_of_pos_of_nonneg (hRnonneg.trans_lt hRlt) hRnonneg)
  have hPos : 0 < (classIntersectionNumber k X C C : ℝ) := by
    rw [hReal,←hRadiusSq]
    calc
      0 < ((d : ℝ)+3-R₁)*((d : ℝ)+3+R₁) := hp
      _ = _ := by ring
  exact_mod_cast hPos

end
end BiranII.JointOrdinary
