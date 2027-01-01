import BiranIINativeHirzebruchPullbackCohomology
import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic

/-! The actual fibre class on F_h and the signed pulled-back
projective-line twists. The Euler characteristic of F^y is y+1
and every higher degree i≥2 vanishes on the actual pullback.
No surface RR, projectivity of F_h, canonical class or numerical
intersection hypothesis is used. -/
namespace BiranII.NativeHirzebruchFibreEuler
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchPullbackCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeHirzebruchFibreClass (k : Type u) [Field k] (h : ℕ) :
    LineBundleClass (nativeHirzebruchSurface k h) :=
  LineBundleClass.pullback (nativeHirzebruchRuling k h) (projectiveLine.twistingSheafClass k 1)

def nativeHirzebruchSignedFibreTwist (k : Type u) [Field k] (h : ℕ) (y : ℤ) :
    InvertibleSheaf (nativeHirzebruchSurface k h) :=
  (InvertibleSheaf.pullback (nativeHirzebruchRuling k h)).obj
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) y,
      inferInstance⟩

theorem actual_native_projective_line_euler_and_higher
    (k : Type u) [Field k] (N : InvertibleSheaf (projectiveLine k)) :
    LineBundleClass.eulerCharBelow k (LineBundleClass.mk N) 3 =
      LineBundleClass.eulerDegree k (LineBundleClass.mk N) + 1 ∧
      ∀ n : ℕ, 2 ≤ n → Subsingleton (Cohomology N.obj n) := by
  let P := projectiveLine k
  have hHigh (n : ℕ) (hn : 2 ≤ n) : Subsingleton (Cohomology N.obj n) :=
    (Pi.basisFun k (Fin 2)).subsingleton_cohomology_proj_of_card_le N.obj n
      (by simpa only [Fintype.card_fin] using hn)
  have hOne : LineBundleClass.eulerCharBelow k (1 : LineBundleClass P) 2 = 1 := by
    rw [LineBundleClass.eulerCharBelow_one, Scheme.Modules.eulerCharBelow_two]
    let _ : Subsingleton (Cohomology (InvertibleSheaf.trivial P).obj 1) :=
      projectiveLine.subsingleton_cohomology_succ_trivial k 0
    have h0 : Module.finrank k (Cohomology (InvertibleSheaf.trivial P).obj 0) = 1 :=
      (projectiveLine.cohomologyZeroTrivialLinearEquiv k).finrank_eq.trans (Module.finrank_self k)
    have h1 : Module.finrank k (Cohomology (InvertibleSheaf.trivial P).obj 1) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  have hDeg := LineBundleClass.eulerDegree_eq_eulerCharBelow_sub k (LineBundleClass.mk N)
  rw [hOne, LineBundleClass.eulerCharBelow_mk] at hDeg
  let _ : Subsingleton (Cohomology N.obj 2) := hHigh 2 le_rfl
  refine ⟨?_,hHigh⟩
  rw [LineBundleClass.eulerCharBelow_mk, show (3:ℕ) = 2+1 from rfl,
    Scheme.Modules.eulerCharBelow_succ, Module.finrank_zero_of_subsingleton]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  omega

theorem actual_native_hirzebruch_fibre_euler_and_higher
    (k : Type u) [Field k] (h : ℕ) (y : ℤ) :
    let _ : (nativeHirzebruchSurface k h).Over (Spec (.of k)) :=
      ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
    LineBundleClass.mk (nativeHirzebruchSignedFibreTwist k h y) =
      nativeHirzebruchFibreClass k h ^ y ∧
    LineBundleClass.eulerCharBelow k (nativeHirzebruchFibreClass k h ^ y) 3 = y+1 ∧
    ∀ n : ℕ, 2 ≤ n → Subsingleton (Cohomology (nativeHirzebruchSignedFibreTwist k h y).obj n) := by
  let P := projectiveLine k
  let X := nativeHirzebruchSurface k h
  let π : X ⟶ P := nativeHirzebruchRuling k h
  let _ : X.Over (Spec (.of k)) := ⟨π ≫ (P ↘ Spec (.of k))⟩
  let N : InvertibleSheaf P :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) y,
      inferInstance⟩
  let M : InvertibleSheaf X := nativeHirzebruchSignedFibreTwist k h y
  let F := nativeHirzebruchFibreClass k h
  have hClass : LineBundleClass.mk M = F ^ y := by
    change LineBundleClass.mk ((InvertibleSheaf.pullback π).obj N) =
      (LineBundleClass.pullback π (projectiveLine.twistingSheafClass k 1)) ^ y
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_zpow]
    exact congrArg (LineBundleClass.pullback π) (projectiveLine.lineBundleClass_twistingSheaf_eq_zpow k y)
  have hObj : M.obj = (Scheme.Modules.pullback π).obj N.obj :=
    InvertibleSheaf.pullback_obj_obj π N
  have hEq (n : ℕ) : Cohomology M.obj n ≃ₗ[k] Cohomology N.obj n :=
    (cohomologyBaseLinearEquivOfIso k (eqToIso hObj) n).trans
      (Classical.choice (actual_native_hirzebruch_pullback_all_degree k h N n))
  have hχ : LineBundleClass.eulerCharBelow k (LineBundleClass.mk M) 3 =
      LineBundleClass.eulerCharBelow k (LineBundleClass.mk N) 3 := by
    rw [LineBundleClass.eulerCharBelow_mk, LineBundleClass.eulerCharBelow_mk,
      Scheme.Modules.eulerCharBelow_def, Scheme.Modules.eulerCharBelow_def]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hEq i).finrank_eq]
  obtain ⟨hχN,hN⟩ := actual_native_projective_line_euler_and_higher k N
  have hDeg : LineBundleClass.eulerDegree k (LineBundleClass.mk N) = y :=
    projectiveLine.eulerDegree_twistingSheafClass k y
  change LineBundleClass.mk M = F ^ y ∧
    LineBundleClass.eulerCharBelow k (F ^ y) 3 = y+1 ∧
    ∀ n : ℕ, 2 ≤ n → Subsingleton (Cohomology M.obj n)
  refine ⟨hClass,?_,fun n hn => ?_⟩
  · rw [← hClass,hχ,hχN,hDeg]
  · let _ := hN n hn
    exact (hEq n).toEquiv.subsingleton

end
end BiranII.NativeHirzebruchFibreEuler
