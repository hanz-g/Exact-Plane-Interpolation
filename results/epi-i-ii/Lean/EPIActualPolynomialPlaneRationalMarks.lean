import EPIPaperICriticalProperRelativeProjectiveX0Affine
import BiranIIOriginalTauFirstPlaneLabels
import EPIOneMarkedReesContraction
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Real rational markings on the original homogeneous Option (Fin 2)
plane, using the genuine X0 affine chart and the exact old markCoordinate
evaluation. Distinct tuples give disjoint closed supports, not an abstract
choice of marks. -/
namespace EPI.ActualPolynomialPlaneRationalMarks
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open BiranII.OriginalTauFirstPlaneLabels EPIOneMarkedRees
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]
local notation "H" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "G" => (MvPolynomial.homogeneousSubmodule (Fin 3) k)

def actualPolynomialPlaneMark (p : k × k) : Spec (CommRingCat.of k) ⟶ Proj H :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate p))) ≫
    xZeroParameterization k ≫ (tauFirstPlaneIso k).inv

theorem actual_polynomial_plane_mark_chart (p : k × k) :
    actualPolynomialPlaneMark k p ≫ (tauFirstPlaneIso k).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate p))) ≫
        xZeroParameterization k := by
  simp only [actualPolynomialPlaneMark,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem actual_polynomial_plane_mark_over_ground (p : k × k) :
    actualPolynomialPlaneMark k p ≫ Proj.toSpecCoeff (R := k) H =
      𝟙 (Spec (CommRingCat.of k)) := by
  have hInv : (tauFirstPlaneIso k).inv ≫ Proj.toSpecCoeff (R := k) H =
      Proj.toSpecCoeff (R := k) G := by
    rw [← tau_first_plane_iso_over_ground k,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  have hEval : CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin 2) k) ≫
      CommRingCat.ofHom (MvPolynomial.eval (markCoordinate p)) = 𝟙 (CommRingCat.of k) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact MvPolynomial.eval_C (f := markCoordinate p) r
  simp only [actualPolynomialPlaneMark,Category.assoc,hInv,
    xZeroParameterization_over_base,← Spec.map_comp,hEval,Spec.map_id]

theorem actual_polynomial_plane_mark_closed (p : k × k) :
    IsClosedImmersion (actualPolynomialPlaneMark k p) := by
  let _ : Subsingleton ↥(Spec (CommRingCat.of k)) := by
    change Subsingleton (PrimeSpectrum k)
    infer_instance
  exact isClosedImmersion_of_comp_eq_id (Proj.toSpecCoeff (R := k) H)
    (actualPolynomialPlaneMark k p) (actual_polynomial_plane_mark_over_ground k p)

theorem actual_polynomial_plane_mark_point_injective :
    Function.Injective (fun p : k × k => actualPolynomialPlaneMark k p (⊥ : PrimeSpectrum k)) := by
  intro p q h
  let _ : IsOpenImmersion (xZeroParameterization k) := xZeroParameterization_isOpenImmersion k
  have hx : Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate p))) (⊥ : PrimeSpectrum k) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate q))) (⊥ : PrimeSpectrum k) :=
    (xZeroParameterization k).isOpenEmbedding.injective
      ((tauFirstPlaneIso k).inv.homeomorph.injective h)
  have hker : RingHom.ker (MvPolynomial.eval (markCoordinate p)) =
      RingHom.ker (MvPolynomial.eval (markCoordinate q)) :=
    congrArg (fun x : ↥(Spec (CommRingCat.of (MvPolynomial (Fin 2) k))) =>
      (show PrimeSpectrum (MvPolynomial (Fin 2) k) from x).asIdeal) hx
  have hcoord (j : Fin 2) : markCoordinate p j = markCoordinate q j := by
    have hp : MvPolynomial.X j - MvPolynomial.C (markCoordinate p j) ∈
        RingHom.ker (MvPolynomial.eval (markCoordinate p)) := by
      simp only [RingHom.mem_ker,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_self]
    have hq : MvPolynomial.X j - MvPolynomial.C (markCoordinate p j) ∈
        RingHom.ker (MvPolynomial.eval (markCoordinate q)) := hker ▸ hp
    have he : markCoordinate q j - markCoordinate p j = 0 := by
      simpa only [RingHom.mem_ker,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C] using hq
    exact (sub_eq_zero.mp he).symm
  exact Prod.ext (hcoord 0) (hcoord 1)

theorem actual_polynomial_plane_mark_support (p : k × k) :
    (((actualPolynomialPlaneMark k p).ker).support : Set ↥(Proj H)) =
      {actualPolynomialPlaneMark k p (⊥ : PrimeSpectrum k)} := by
  let _ : IsClosedImmersion (actualPolynomialPlaneMark k p) :=
    actual_polynomial_plane_mark_closed k p
  let _ : Subsingleton ↥(Spec (CommRingCat.of k)) := by
    change Subsingleton (PrimeSpectrum k)
    infer_instance
  let o : ↥(Spec (CommRingCat.of k)) := (⊥ : PrimeSpectrum k)
  have hr : Set.range (actualPolynomialPlaneMark k p) = {actualPolynomialPlaneMark k p o} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact Set.mem_singleton_iff.mpr (congrArg (actualPolynomialPlaneMark k p) (Subsingleton.elim z o))
    · intro hx
      exact ⟨o,(Set.mem_singleton_iff.mp hx).symm⟩
  calc
    _ = closure (Set.range (actualPolynomialPlaneMark k p)) :=
      Scheme.Hom.support_ker _
    _ = Set.range (actualPolynomialPlaneMark k p) :=
      (actualPolynomialPlaneMark k p).isClosedEmbedding.isClosed_range.closure_eq
    _ = _ := hr

theorem actual_polynomial_plane_mark_roster_disjoint
    {ι : Type v} (p : ι → k × k) (hp : Function.Injective p) :
    Pairwise (fun a b => Disjoint
      (((actualPolynomialPlaneMark k (p a)).ker).support : Set ↥(Proj H))
      (((actualPolynomialPlaneMark k (p b)).ker).support : Set ↥(Proj H))) := by
  intro a b hab
  rw [actual_polynomial_plane_mark_support,actual_polynomial_plane_mark_support]
  apply Set.disjoint_singleton_left.mpr
  intro h
  exact hab (hp (actual_polynomial_plane_mark_point_injective k (Set.mem_singleton_iff.mp h)))

end
end EPI.ActualPolynomialPlaneRationalMarks
