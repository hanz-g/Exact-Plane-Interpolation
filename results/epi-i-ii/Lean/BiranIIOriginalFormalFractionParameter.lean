import BiranIIOriginalSurfaceAffineZeroMark
import BiranIIOriginalPointedCoordinateGraph
import BiranIIOriginalSelectedFormalBranchFlat
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! The same actual formal polynomial parameter at the generic point:
the map sends X to the literal nonzero fraction X, lies over the original
ground-field structure, and is disjoint from the original parameter zero. -/
namespace BiranII.OriginalFormalFractionParameter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalPointedCoordinateGraph
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "L" => (FractionRing A)
local notation "q" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* A) PowerSeries.X)

def formalFractionParameterRing : Polynomial k →+* L :=
  (algebraMap A L).comp q

def formalFractionParameter : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (formalFractionParameterRing k))

theorem actual_formal_fraction_parameter_comp :
    (Spec.map (CommRingCat.ofHom (algebraMap A L))) ≫
      Spec.map (CommRingCat.ofHom q) = formalFractionParameter k :=
  (Spec.map_comp (CommRingCat.ofHom q) (CommRingCat.ofHom (algebraMap A L))).symm

theorem actual_formal_fraction_parameter_over_ground :
    formalFractionParameter k ≫ originalParameterProjection k =
      Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
  unfold formalFractionParameter originalParameterProjection
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change algebraMap A L (q (Polynomial.C c)) = algebraMap k L c
  rw [show q (Polynomial.C c) = PowerSeries.C c from Polynomial.eval₂_C _ _]
  rw [PowerSeries.C_eq_algebraMap]
  exact (IsScalarTower.algebraMap_apply k A L c).symm

theorem actual_formal_fraction_parameter_away :
    Disjoint (Set.range (formalFractionParameter k)) (Set.range (parameterZero (k := k))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have hx : formalFractionParameterRing k Polynomial.X ≠ 0 := by
    change algebraMap A L (q Polynomial.X) ≠ 0
    rw [show q Polynomial.X = PowerSeries.X from Polynomial.eval₂_X _ _]
    exact fun h => PowerSeries.X_ne_zero (R := k)
      ((IsFractionRing.injective A L) (h.trans (map_zero (algebraMap A L)).symm))
  have hMem : (Polynomial.X : Polynomial k) ∈ (parameterZero y).asIdeal := by
    change Polynomial.evalRingHom (0 : k) Polynomial.X ∈ y.asIdeal
    rw [show Polynomial.evalRingHom (0 : k) Polynomial.X = 0 from Polynomial.eval_X]
    exact Ideal.zero_mem _
  have h := hy ▸ hMem
  change formalFractionParameterRing k Polynomial.X ∈ x.asIdeal at h
  have hbot : x.asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal
    (Subsingleton.elim (x : PrimeSpectrum L) (⊥ : PrimeSpectrum L))
  exact hx (by rwa [hbot,Ideal.mem_bot] at h)

end
end BiranII.OriginalFormalFractionParameter
