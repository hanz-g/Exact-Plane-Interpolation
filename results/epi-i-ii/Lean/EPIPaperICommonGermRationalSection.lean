import EPIPaperICommonGeometricJetCost

/-! An affine neighbourhood of a rational point and its actual residue homomorphism. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}

open AlgebraicGeometry.Scheme.Modules
open Lift (atOpen at_comp at_same cut_before)
open TopologicalSpace
attribute [local instance] BinaryFrame.openAlgebra
variable {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {I : Z.IdealSheafData} {U : Z.Opens}

structure RationalSection (K : Type u) [Field K] {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    (I : Z.IdealSheafData) where
  x : SpecOf K ⟶ Z
  base : x ≫ (Z ↘ Spec (.of K)) = 𝟙 _
  cut : I = x.ker

variable (P : RationalSection K I)

theorem RationalSection.full (p : (I.support : Set Z) ⊆ U) : ⊤ ≤ P.x ⁻¹ᵁ U := by
  intro x _
  apply p
  have k : (I.support : Set Z) = closure (Set.range P.x) :=
    (congrArg (fun J : Z.IdealSheafData => (J.support : Set Z)) P.cut).trans P.x.support_ker
  exact k.symm ▸ subset_closure (Set.mem_range_self x)

def RationalSection.residue (p : (I.support : Set Z) ⊆ U) :
    Γ(Z,U) →ₐ[K] K where
  toRingHom := (Scheme.ΓSpecIso (.of K)).hom.hom.comp (atOpen P.x (P.full p))
  commutes' := by
    intro y
    change (Scheme.ΓSpecIso (.of K)).hom
      (atOpen P.x (P.full p) (BinaryFrame.baseMap U.leTop (baseRingToGlobalSections K Z y))) = _
    rw [cut_before P.x (P.full p) _ le_top]
    have e : P.x.appTop (baseRingToGlobalSections K Z y) =
        (Scheme.ΓSpecIso (.of K)).inv y := by
      rw [baseRingToGlobalSections_apply,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,P.base]
      rfl
    exact (congrArg (fun r => (Scheme.ΓSpecIso (.of K)).hom r)
      ((ConcreteCategory.congr_hom P.x.appLE_eq_app _).trans e)).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id _)

end
end EPI.Incidence.Coble.TwoWeights.Branch
