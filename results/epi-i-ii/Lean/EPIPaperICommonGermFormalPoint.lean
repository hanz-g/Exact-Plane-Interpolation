import EPIPaperICommonGermTrace

/-! One faithful formal point of the actual curve for all twists and weights. -/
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

open BlowBase (coordsOf)
variable {C : Realized K (strict v A)} {G : Realized K (strict v B)}
variable (i : Function.Injective v) (p : MarkedMeet.Single v A B f s P) (t : AtPoint ρ P)


open scoped TensorProduct

theorem injective (z : Function.Injective (ρ.toLinearMap.liftBaseChange S)) :
    Function.Injective ρ := by
  intro x y e
  apply Algebra.TensorProduct.includeRight_injective (B:=Coord s)
    (algebraMap K S).injective
  apply z
  change ρ.toLinearMap.liftBaseChange S (1 ⊗ₜ[K] x) =
    ρ.toLinearMap.liftBaseChange S (1 ⊗ₜ[K] y)
  simpa using e

structure AtTrace {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    (I : Z.IdealSheafData) (S : Type u) [Field S] [Algebra K S] where
  g : SpecOf (PowerSeries S) ⟶ Z
  base : g ≫ (Z ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K (PowerSeries S)))
  dense : IsSchemeTheoreticallyDominant g
  onTrace : I ≤ (centre S ≫ g).ker

variable [IsAlgClosed K]
include i p in
theorem formal_point [Infinite K] (S : Type u) [Field S] [Algebra K S]
    (a : Actual v A f) (b : Actual v B s) (ps : Prime s)
    (u : C.ideal = FiberEquation.curve v A.1.toNat f)
    (r : G.ideal = FiberEquation.curve v B.1.toNat s) [IsReduced G.ideal.subscheme] :
    Nonempty (AtTrace (K:=K) (BinaryFrame.traceIdeal G C.ideal) S) := by
  obtain ⟨ρ,h,_,l⟩ := parameterized_branch ps p.cross (x:=PowerSeries.X (R:=S))
    PowerSeries.constantCoeff_X PowerSeries.X_ne_zero
  obtain ⟨g,e,d⟩ := on_curve i p h b (injective l) r
  refine ⟨⟨g,?_,d,through_other i p h a b u e⟩⟩
  change g ≫ G.ideal.subschemeι ≫ _ = _
  rw [← Category.assoc,e]
  exact surface_base i p h

end
end EPI.Incidence.Coble.TwoWeights.Branch
