import BiranIIProjectiveLabelledHyperplaneAway
import BiranIIProjectiveLabelledHyperplaneClosed
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Ideal-sheaf restrictions of the actual labelled polynomial hyperplane
on the identical projective standard opens. -/
namespace BiranII.ProjectiveLabelledHyperplaneIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MvPolynomial HomogeneousLocalization
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.ProjectiveLabelledHyperplaneAway
open BiranII.ProjectiveLabelledHyperplaneClosed
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {k : Type (max u v)} [CommRing k] (a : σ)
local notation "σa" => ({b : σ // b ≠ a})
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "H" => (MvPolynomial.homogeneousSubmodule σa k)

local notation "j" => (projectiveLabelledHyperplane (k := k) a)
local notation "target" b:arg => (Proj.awayι G (MvPolynomial.X b) (BiranII.ProjectiveLabelledHyperplaneAway.mem_coord (k := k) b) Nat.one_pos)
local notation "source" b:arg => (Proj.awayι H (MvPolynomial.X b) (BiranII.ProjectiveLabelledHyperplaneAway.mem_coord (k := k) b) Nat.one_pos)
local notation "ell" b:arg => (Spec.map (CommRingCat.ofHom (projectiveLabelledHyperplaneAway (k := k) a b)))

theorem projective_labelled_hyperplane_chart_cartesian (b : σa) :
    IsPullback (ell b) (source b) (target b.val) j := by
  apply IsOpenImmersion.isPullback
  · exact projective_labelled_hyperplane_away_square a b
  · rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
    exact projective_labelled_hyperplane_preimage_X_forget a b

theorem projective_labelled_hyperplane_ideal_on_surviving_chart (b : σa) :
    (j).ker.comap (target b.val) = (ell b).ker := by
  let _ : IsClosedImmersion j := projective_labelled_hyperplane_isClosedImmersion (k := k) a
  have Hc := projective_labelled_hyperplane_chart_cartesian (k := k) a b
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j (target b.val),
    ← Hc.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

theorem projective_labelled_hyperplane_ideal_on_deleted_chart :
    (j).ker.comap (target a) = ⊤ := by
  have hD : Disjoint (Set.range (target a)) (Set.range j) := by
    apply Set.disjoint_left.mpr
    intro z hz₁ hz₂
    obtain ⟨y, hy⟩ := hz₂
    have hx : z ∈ (target a).opensRange := hz₁
    rw [Proj.opensRange_awayι] at hx
    have hy' : y ∈ j ⁻¹ᵁ (Proj.basicOpen G (MvPolynomial.X a)) := by
      change j y ∈ Proj.basicOpen G (MvPolynomial.X a)
      exact hy.symm ▸ hx
    rw [projective_labelled_hyperplane_preimage_X_zero] at hy'
    exact hy'
  let _ : IsClosedImmersion j := projective_labelled_hyperplane_isClosedImmersion (k := k) a
  let _ : IsEmpty ↥(pullback (target a) j) := Scheme.isEmpty_pullback_iff.mpr hD
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j (target a)]
  exact Scheme.ker_eq_top_of_isEmpty (pullback.fst (target a) j)

end
end BiranII.ProjectiveLabelledHyperplaneIdeal
