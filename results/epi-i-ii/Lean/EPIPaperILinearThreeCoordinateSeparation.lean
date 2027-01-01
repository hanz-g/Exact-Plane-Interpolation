import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Exact linear separation: a one-dimensional source for the common
kernel of coordinates zero and two, and a nonzero cross coordinate on
the image of one source vector, force the three-coordinate map to be
injective. Equal native ranks supply the same map as a linear iso. -/
namespace EPIPaperI.LinearThreeCoordinateSeparation
open Function
set_option autoImplicit false
noncomputable section
universe u v w t
variable {K : Type u} [Field K] {U : Type v} {V : Type w} {W : Type t}
variable [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

theorem linear_three_coordinate_injective
    (m : Fin 3 → V →ₗ[K] W) (δ : U →ₗ[K] V) (u₀ : U)
    (hU : Module.finrank K U = 1)
    (hAxis : ∀ z : V, (m 0 z = 0 ∧ m 2 z = 0) ↔ ∃ y : U, δ y = z)
    (hCross : m 1 (δ u₀) ≠ 0) :
    Injective (LinearMap.pi m) := by
  have hu : u₀ ≠ 0 := by
    intro h
    exact hCross (by simp [h])
  refine (injective_iff_map_eq_zero (LinearMap.pi m)).mpr ?_
  intro z hz
  have hTest (j : Fin 3) : m j z = 0 := by
    have hh := congrFun hz j
    change m j z = 0 at hh
    exact hh
  obtain ⟨y,hy⟩ := (hAxis z).mp ⟨hTest 0,hTest 2⟩
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hU hu y
  have hzEq : z = c • δ u₀ := by
    calc
      _ = δ y := hy.symm
      _ = δ (c • u₀) := congrArg δ hc.symm
      _ = _ := δ.map_smul c u₀
  have hKill : c • m 1 (δ u₀) = 0 := by
    calc
      _ = m 1 (c • δ u₀) := ((m 1).map_smul c (δ u₀)).symm
      _ = m 1 z := congrArg (m 1) hzEq.symm
      _ = 0 := hTest 1
  have hc₀ : c = 0 := (smul_eq_zero.mp hKill).resolve_right hCross
  exact hzEq.trans (by rw [hc₀,zero_smul])

def linearThreeCoordinateEquiv
    [FiniteDimensional K V] [FiniteDimensional K W]
    (m : Fin 3 → V →ₗ[K] W) (δ : U →ₗ[K] V) (u₀ : U)
    (hU : Module.finrank K U = 1)
    (hAxis : ∀ z : V, (m 0 z = 0 ∧ m 2 z = 0) ↔ ∃ y : U, δ y = z)
    (hCross : m 1 (δ u₀) ≠ 0)
    (hV : Module.finrank K V = 3) (hW : Module.finrank K W = 1) :
    V ≃ₗ[K] (Fin 3 → W) := by
  have hRankPi : Module.finrank K (Fin 3 → W) = 3 := by
    simp [Module.finrank_pi_fintype,hW]
  exact LinearMap.linearEquivOfInjective (LinearMap.pi m)
    (linear_three_coordinate_injective m δ u₀ hU hAxis hCross)
    (hV.trans hRankPi.symm)

theorem linear_three_coordinate_equiv_apply
    [FiniteDimensional K V] [FiniteDimensional K W]
    (m : Fin 3 → V →ₗ[K] W) (δ : U →ₗ[K] V) (u₀ : U)
    (hU : Module.finrank K U = 1)
    (hAxis : ∀ z : V, (m 0 z = 0 ∧ m 2 z = 0) ↔ ∃ y : U, δ y = z)
    (hCross : m 1 (δ u₀) ≠ 0)
    (hV : Module.finrank K V = 3) (hW : Module.finrank K W = 1) (z : V) (j : Fin 3) :
    linearThreeCoordinateEquiv m δ u₀ hU hAxis hCross hV hW z j = m j z := by
  rfl

end
end EPIPaperI.LinearThreeCoordinateSeparation
