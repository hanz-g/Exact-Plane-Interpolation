import EPIPaperICommonGermRationalSection

/-! The ideal on the chosen chart equals the kernel of its K-linear residue map. -/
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
variable (P : RationalSection K I)

theorem RationalSection.kernel (p : (I.support : Set Z) ⊆ U) (a : IsAffineOpen U) :
    I.ideal ⟨U,a⟩ = RingHom.ker (P.residue p).toRingHom := by
  have k : ∀ (V : (SpecOf K).Opens) (e : V = P.x ⁻¹ᵁ U),
      RingHom.ker (P.x.app U).hom = RingHom.ker (atOpen P.x e.le) := by
    rintro _ rfl
    rw [atOpen,Scheme.Hom.appLE_eq_app]
  refine (congrArg (fun J : Z.IdealSheafData => J.ideal ⟨U,a⟩) P.cut).trans ?_
  rw [Scheme.Hom.ker_apply,k ⊤ (top_unique (P.full p)).symm]
  ext x
  rw [RingHom.mem_ker,RingHom.mem_ker]
  change atOpen P.x (P.full p) x = 0 ↔
    (Scheme.ΓSpecIso (.of K)).hom (atOpen P.x (P.full p) x) = 0
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (.of K)).hom).injective).symm

end
end EPI.Incidence.Coble.TwoWeights.Branch
