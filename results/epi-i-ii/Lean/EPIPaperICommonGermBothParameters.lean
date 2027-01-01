import EPIPaperICommonGermGeometry

/-! At the other branch the same construction interchanges the two transverse equations. -/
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

open BinaryFrame Disk
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v A)} {G : Realized K (strict v B)}
    {t : AtTrace (K:=K) (traceIdeal G C.ideal) K}

theorem reverse_crossing (p : MarkedMeet.Single v A B f s P) :
    MarkedMeet.Single v B A s f P := by
  refine ⟨⟨p.cross.1,p.cross.2.2.1,p.cross.2.1,?_⟩,fun x h k => p.only x k h⟩
  intro q
  apply p.cross.2.2.2
  intro i j
  exact (mul_comm _ _).trans ((q j i).trans (mul_comm _ _))

theorem both_parameters [IsAlgClosed K] [Infinite K]
    [IsReduced C.ideal.subscheme] [IsReduced G.ideal.subscheme]
    (i : Function.Injective v) (p : MarkedMeet.Single v A B f s P)
    (a : Actual v A f) (b : Actual v B s) (pf : Prime f) (ps : Prime s)
    (u : C.ideal = FiberEquation.curve v A.1.toNat f)
    (r : G.ideal = FiberEquation.curve v B.1.toNat s)
    (w : Lift.MeetsAway C G) : UniformPowers i C G ∧ UniformPowers i G C :=
  ⟨uniform_powers i p a b ps u r w,
   uniform_powers i (reverse_crossing p) b a pf r u w.symm⟩

end
end EPI.Incidence.Coble.TwoWeights.Branch
