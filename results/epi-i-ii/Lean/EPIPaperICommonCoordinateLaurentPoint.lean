import EPIPaperICommonCoordinateTwoNodes

/-! I, §7.1. The same four Laurent points on the ordinary coordinate line. -/

namespace EPI.FastChain.Coordinate
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open IsLocalRing Polynomial
universe u
variable {K : Type u} [Field K] {R Z : Scheme.{u}}
    {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R}

section
/-! I, §7.1. Finite and reciprocal Laurent substitutions on the generic point of a branch. -/
open Pole

def genericArc {Y : Scheme.{u}} (f : Spec (.of (PowerSeries K)) ⟶ Y) :
    Spec (.of (LaurentSeries K)) ⟶ Y := Spec.map (CommRingCat.ofHom (seriesIn K)) ≫ f

def taylorMap (a : K) := (seriesIn K).comp (atPoint a)

theorem coarse_eq (a : K) : finiteMap one_ne_zero a = atPoint a := by
  apply RingHom.ext
  intro p
  exact PowerSeries.expand_one_apply _

theorem taylor_inj (a : K) : Function.Injective (taylorMap a) :=
  (seriesIn_injective K).comp (by rw [← coarse_eq]; exact finite_inj _ _)

theorem reciprocal_relation (K : Type u) [Field K] :
    LineCover.Reciprocal (taylorMap (0:K)) (reverseMap K one_ne_zero) := by
  rw [taylorMap,← coarse_eq]
  exact reverse_reciprocal _ _

theorem generic_arc (a : K) : genericArc (Completion.arc a) =
    Spec.map (CommRingCat.ofHom (taylorMap a)) := by
  rw [genericArc,Completion.arc,← Spec.map_comp]
  rfl
end

section
/-! I, §7.1. A common Laurent point of the two coordinate charts. -/
variable {S : Type u} [CommRing S] {φ ψ : K[X] →+* S}

theorem polynomial_point (φ : K[X] →+* S) (i : Fin 2) :
    Spec.map (CommRingCat.ofHom φ) ≫ polynomialChartι K i =
      polynomialPoint K (φ.comp C) i (φ X) := by
  rw [polynomialPoint_def]
  have t : eval₂RingHom (φ.comp C) (φ X) = φ := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [coe_eval₂RingHom,eval₂_C]
      rfl
    rw [coe_eval₂RingHom,eval₂_X]
  rw [t]

theorem reciprocal_points (u : LineCover.Reciprocal φ ψ) :
    Spec.map (CommRingCat.ofHom φ) ≫ polynomialChartι K 0 =
      Spec.map (CommRingCat.ofHom ψ) ≫ polynomialChartι K 1 := by
  rw [polynomial_point,polynomial_point,u.constants]
  exact polynomialPoint_rev_of_mul_eq_one K _ 0 u.inverse
end

section
/-! I, §7.1. The fourth generic arc is the reciprocal substitution on the same ordinary coordinate. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
open Pole
namespace Reciprocal
variable (A : Reciprocal D)

theorem branch_generic (i : Fin 3) :
    genericArc (A.branch i ≫ D.ν) =
      Spec.map (CommRingCat.ofHom (taylorMap (A.z i))) ≫ A.j ≫ D.ν := by
  rw [← generic_arc,branch,genericArc,genericArc,Category.assoc,Category.assoc]

theorem last_generic :
    genericArc (A.lastBranch ≫ D.ν) =
      Spec.map (CommRingCat.ofHom (reverseMap K one_ne_zero)) ≫ A.j ≫ D.ν := by
  rw [lastBranch,show genericArc ((Completion.arc 0 ≫ A.atLast) ≫ D.ν) =
    genericArc (Completion.arc (0:K)) ≫ A.atLast ≫ D.ν by
      unfold genericArc; simp only [Category.assoc],generic_arc,atLast,A.finite_chart,
    Category.assoc,Category.assoc,← Category.assoc _ (polynomialChartι K 0),
    reciprocal_points (reciprocal_relation K),Category.assoc]

end Reciprocal
end

end
end EPI.FastChain.Coordinate
