import EPIPaperICommonSymmetricAnySubline
import EPIPaperICommonGermPureRankInput

/-! Independent rank examples on the original fast curve with arbitrary kernel lines -/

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
/-! The actual point at the fast end and its degree-nine conormal line -/
theorem MarkedRows.fast_line_data
    (c : Crossing.One v 67 f 6 s O) (z : SamePair v f s) :
    Nonempty (RationalSection K A.markAtThree) ∧
      (conormalBundle A.C.cartier).eulerDegree K = 9 := by
  obtain ⟨t,_,_,m,e,_⟩ := c
  have a : A.G.ideal ⊔ A.C.ideal = t.ker := by
    rw [A.curveS,A.curveF]
    exact (sup_comm _ _).trans e
  obtain ⟨p,k,b⟩ := trace_section a
  have h : p ≫ (A.C.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _ :=
    (Category.assoc p _ (BlowCenter.family (coordsOf v))).symm.trans
      ((congrArg (fun w : SpecOf K ⟶ BlowBase.general v => w ≫ BlowCenter.family (coordsOf v)) k).trans m)
  have i : NormalData K A.C.ideal 10 := by rw [A.curveF]; exact z.swift
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  have d : (conormalBundle A.C.cartier).eulerDegree K = 9 := by
    rw [conormal_by_genus A.C.cartier p i h A.genusF]
    decide
  exact ⟨⟨p,h,b⟩,d⟩

def MarkedRows.firstAux (D : Div) (P : Powers) (z : ℚ) : Prop :=
  anyBound K (conormalBundle A.C.cartier) A.markAtThree
    (order z.den z.num.toNat P.a.toNat P.b.toNat) (P.a.toNat-1) (A.fastOn D) 0

variable {A}
def MarkedRows.PointedFast.secondAux (D : Div) (P : Powers) (z : ℚ) (d : ℕ) : Prop :=
  poleBound K (conormalBundle A.C.cartier) A.markAtThree
    (order z.den z.num.toNat P.a.toNat P.b.toNat) P.a.toNat
      (withPole b.cartier ⊗ A.fastOn D) d
end

section
/-! The fast examples can be on different bundles with different prescribed global sublines -/
variable [IsAlgClosed K] [CharZero K]

theorem MarkedRows.first_aux_iff
    (c : Crossing.One v 67 f 6 s O) (j : SamePair v f s) (t : FastData D P z) :
    A.firstAux D P z ↔ A.firstPure D P z := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  obtain ⟨⟨x⟩,h⟩ := A.fast_line_data c j
  unfold MarkedRows.firstAux MarkedRows.firstPure
  rw [x.cut]
  exact anyBound.zero K x.x x.base A.genusF h (mono_order _ _ _ _)
    (order_step (contact_three t.contact).le _ _) (A.fastOn D) _

variable {A}

theorem MarkedRows.PointedFast.second_aux_iff
    (c : Crossing.One v 67 f 6 s O) (j : SamePair v f s) (t : FastData D P z) (d : ℕ) :
    b.secondAux D P z d ↔ b.secondPure D P z d := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  obtain ⟨⟨x⟩,h⟩ := A.fast_line_data c j
  unfold MarkedRows.PointedFast.secondAux MarkedRows.PointedFast.secondPure
  rw [x.cut]
  exact poleBound.iff K x.x x.base A.genusF h (mono_order _ _ _ _)
    (order_step (contact_three t.contact).le _ _) (withPole b.cartier ⊗ A.fastOn D) _ _
end

section
/-! Independent rank hypotheses for the fast cone without a prescribed global kernel type -/
def MarkedRows.auxPoles (O : Fin 2 → K) (D : Div) (P : Powers) (z : ℚ) (d : ℕ) : Prop :=
  ∃ (g : Bin K) (T : Finset K), res f g ≠ 0 ∧
    ∀ (Q : Fin 2 → K), (∀ l, Q ≠ markCoordinate (v l)) → Q ≠ O →
      eval Q f = 0 → eval Q s ≠ 0 → eval Q g ≠ 0 → eval Q s ∉ T →
      ∀ b : A.PointedFast Q, b.secondAux D P z d

def MarkedRows.auxiliaryTests (O : Fin 2 → K) (N : A.G.rows) : Prop :=
  ConeEventually (fun D m => Critical D m →
    let B := EPI.Mixed.select D m
    let u := EPI.Mixed.speed D m
    Prepared v D m B u → FastData D B u →
    A.firstAux D B u ∧ A.auxPoles O D B u
      (min (finrank K (A.survivingOnFast N D B u)) (fastNeed D B u).toNat))
    EPI.Tail.r (fun _ => 1)


theorem MarkedRows.independent_of_auxiliary [IsAlgClosed K] [CharZero K]
    (c : Crossing.One v 67 f 6 s O) (j : SamePair v f s)
    (h : A.auxiliaryTests O N) : A.independentTests O N := by
  obtain ⟨ε,t,M,n,l⟩ := h
  refine ⟨ε,t,M,n,?_⟩
  intro D m u w e _ _ a r
  obtain ⟨x,g,T,i,y⟩ := l D m u w e a r
  refine ⟨(A.first_aux_iff c j r).mp x,g,T,i,?_⟩
  intro Q h₁ h₂ h₃ h₄ h₅ h₆ b
  exact (b.second_aux_iff c j r _).mp (y Q h₁ h₂ h₃ h₄ h₅ h₆ b)
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
