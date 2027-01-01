import EPIPaperICommonSymmetricIndependentRanks
import EPIPaperICommonGermOpenExtensionsOnFast

/-! The separate pure examples imply the simultaneous pencil input on the original fast component -/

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

section
/-! Independent pure examples give a common moving row at the prescribed fast point -/
variable (A)
def MarkedRows.firstPure (D : Div) (P : Powers) (z : ℚ) : Prop :=
  ∃ R : A.C.rows, weighted R.i R.p A.markAtThree
    (order z.den z.num.toNat P.a.toNat P.b.toNat) (P.a.toNat-1) (A.fastOn D).obj = ⊥

variable {A}
def MarkedRows.PointedFast.secondPure (D : Div) (P : Powers) (z : ℚ) (d : ℕ) : Prop :=
  ∃ R : A.C.rows, finrank K (actualSaturatedWeightedSections (K:=K) R.i R.p A.markAtThree
    (order z.den z.num.toNat P.a.toNat P.b.toNat) (P.a.toNat-1)
    ((withPole b.cartier).obj ⊗ (A.fastOn D).obj)) + d ≤ P.a.toNat

theorem MarkedRows.PointedFast.independent [Infinite K] (k : SamePair v f s)
    (h : GeneralExtension K (conormalBundle A.C.cartier) (A.markAtThree^3) b.pole.x)
    (d : ℕ) (x : A.firstPure D P z) (y : b.secondPure D P z d) :
    ∃ R : A.C.rows, b.pureRanks R D P z d ∧
      MovingRow K (conormalBundle A.C.cartier) (A.markAtThree^3) b.pole.x R := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  have i : NormalData K A.C.ideal 10 := by rw [A.curveF]; exact k.swift
  have n : (conormalBundle A.C.cartier).eulerDegree K = 9 := by
    rw [conormal_by_genus A.C.cartier b.pole.x i b.pole.base A.genusF]
    decide
  obtain ⟨R,r,t⟩ := h.two_ranks _ _ (A.fastOn D) _ P.a.toNat b.pole.x
    b.pole.base A.genusF n (withPole b.cartier) A.markAtThree
    (mono_order z.num.toNat z.den P.a.toNat P.b.toNat) d x y
  exact ⟨R,t,r⟩
end

section
/-! Intersection with the good moving locus only enlarges the finite set of slow values -/
variable (A)

/-- The pole-dependent example need not be the untwisted example. -/
def MarkedRows.purePoles (O : Fin 2 → K) (D : Div) (P : Powers) (z : ℚ) (d : ℕ) : Prop :=
  ∃ (g : Bin K) (T : Finset K), res f g ≠ 0 ∧
    ∀ (Q : Fin 2 → K), (∀ l, Q ≠ markCoordinate (v l)) → Q ≠ O →
      eval Q f = 0 → eval Q s ≠ 0 → eval Q g ≠ 0 → eval Q s ∉ T →
      ∀ b : A.PointedFast Q, b.secondPure D P z d

def MarkedRows.saturation : Prop :=
  ∀ {Q : Fin 2 → K} (b : A.PointedFast Q) (R : A.C.rows),
    saturatedSections (R.E ⊗ b.cut.sheaf)

theorem MarkedRows.from_independent [IsAlgClosed K] [CharZero K]
    (c : Crossing.One v 67 f 6 s O) (k : SamePair v f s)
    (sat : A.saturation) (d : ℕ) (x : A.firstPure D P z) (y : A.purePoles O D P z d) :
    A.atGeneralPole O D P z d := by
  classical
  obtain ⟨B,fB⟩ := A.extensions_off_values c k
  obtain ⟨g,T,n,e⟩ := y
  refine ⟨g,T ∪ B,n,?_⟩
  intro Q u v hf s' g' w b
  have a := e Q u v hf s' g' (fun h => w (Finset.mem_union_left B h)) b
  have l := (fB b (fun h => w (Finset.mem_union_right T h))).2
  obtain ⟨R,r,m⟩ := b.independent k l d x a
  exact ⟨R,r,b.directions_of_moving R m (sat b R)⟩
end

section
/-! Only individual rank examples remain in the cone input for fixed-end rows -/
variable (A)

def MarkedRows.independentTests (O : Fin 2 → K) (N : A.G.rows) : Prop :=
  ConeEventually (fun D m => Critical D m →
    let B := EPI.Mixed.select D m
    let u := EPI.Mixed.speed D m
    Prepared v D m B u → FastData D B u →
    A.firstPure D B u ∧ A.purePoles O D B u
      (min (finrank K (A.survivingOnFast N D B u)) (fastNeed D B u).toNat))
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.independent_cone [CharZero K] [IsAlgClosed K]
    (c : Crossing.One v 67 f 6 s O) (k : SamePair v f s)
    (sat : A.saturation) (h : A.independentTests O N) : A.simultaneous O N := by
  obtain ⟨ε,t,M,n,l⟩ := h
  refine ⟨ε,t,M,n,?_⟩
  intro D m u w e _ _ a r
  obtain ⟨x,y⟩ := l D m u w e a r
  exact A.from_independent c k sat _ x y
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
