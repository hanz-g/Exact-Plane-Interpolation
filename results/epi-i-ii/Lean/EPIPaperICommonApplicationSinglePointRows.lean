import EPIPaperICommonSymmetricSinglePole
import EPIPaperICommonGermAuxiliaryRankInput

/-! Two independent rank tests on the fast curve with no branch and no prescribed pole -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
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
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable {A : MarkedRows v f s}

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}

open scoped Polynomial
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_readout)
variable (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))

open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble (restrictTo)
open MvPolynomial hiding X C constantCoeff
open EPI.Incidence.Coble.BlowBase (coordsOf)
open EPI.Incidence.Coble.ProjCoordinates
variable (N : A.G.rows)
variable {O : Fin 2 → K}

variable {Q : Fin 2 → K} (b : A.PointedFast Q)

open TauCeti.AlgebraicGeometry (InvertibleSheaf)

open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
variable {O₀ : A.C.ideal.subscheme.Opens}
open EPI.NativeSymmetricLineSheaf
open EPIPaperI.ActualInitialWeightIdeals
open EPI.NativeMatchedPoleFirstOrder
variable (R : A.C.rows)
open EPI.Incidence.Coble.SectionCurve
open IsLocalRing
open BinaryFrame.Presented
variable (A)

section
/-! A single point of the fast genus two curve, with no local branch or avoidance hypothesis -/
include A in
theorem MarkedRows.res_one : res f 1 ≠ 0 := by
  intro h
  obtain ⟨g,k⟩ := res_zero.mp h
  have t : g ≠ 0 := fun y => one_ne_zero (k.trans (by rw [y,mul_zero]))
  have r := congrArg totalDegree k
  rw [totalDegree_one,totalDegree_mul_of_isDomain A.X.nz t] at r
  have u : (totalDegree f : ℤ) = 67 := A.X.degree
  omega

def MarkedRows.onePole (D : Div) (P : Powers) (z : ℚ) (d : ℕ) : Prop :=
  ∃ (q : SpecOf K ⟶ A.C.ideal.subscheme) (c : q.ker.IsEffectiveCartier),
    q ≫ (A.C.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _ ∧
      poleBound K (conormalBundle A.C.cartier) A.markAtThree
        (order z.den z.num.toNat P.a.toNat P.b.toNat) P.a.toNat (withPole c ⊗ A.fastOn D) d
end

section
/-! The actual fast curve turns the one-point test into the finite set of exceptions -/
theorem MarkedRows.auxPoles_of_one [IsAlgClosed K]
    (d : ℕ) (h : A.onePole D P z d) : A.auxPoles O D P z d := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  obtain ⟨x⟩ := rational_trace A.meet.symm
  obtain ⟨q,c,t,k⟩ := h
  have a := poleBound.one (M:=conormalBundle A.C.cartier) K A.markAtThree q t c x
    A.genusF (A.fastOn D) (mono_order _ _ _ _) P.a.toNat d k
  obtain ⟨T,u⟩ := A.pole_values a
  refine ⟨1,T,A.res_one,?_⟩
  intro Q _ _ _ _ _ v b
  exact u b v b.cartier
end

section
/-! Two independent rank examples, just one positive point and no moving arc -/
def MarkedRows.singleTests (N : A.G.rows) : Prop :=
  ConeEventually (fun D m => Critical D m →
    let B := EPI.Mixed.select D m
    let u := EPI.Mixed.speed D m
    Prepared v D m B u → FastData D B u →
    A.firstAux D B u ∧ A.onePole D B u
      (min (finrank K (A.survivingOnFast N D B u)) (fastNeed D B u).toNat))
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.auxiliary_of_single [IsAlgClosed K]
    (h : A.singleTests N) : A.auxiliaryTests O N := by
  obtain ⟨ε,t,M,n,l⟩ := h
  refine ⟨ε,t,M,n,?_⟩
  intro D m u w e _ _ a r
  obtain ⟨x,y⟩ := l D m u w e a r
  exact ⟨x,A.auxPoles_of_one _ y⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
