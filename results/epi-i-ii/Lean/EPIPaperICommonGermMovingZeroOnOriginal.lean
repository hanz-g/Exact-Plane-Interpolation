import EPIPaperICommonApplicationDirectionsOfMatched
import EPIPaperICommonSymmetricMarkedDegrees
import EPIPaperICommonSymmetricMovingZero
import EPIPaperISectionCurveTrace
import EPIPaperICommonGermCentralMarkedRows

/-! The four ranks and general section on the original geometric generic curve -/

/-! An actual extension on the original degree sixty-seven branch for the original cubic trace -/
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
variable (A) [CharZero K] [IsAlgClosed K]

theorem MarkedRows.moving_zero_witness (c : Crossing.One v 67 f 6 s O) (z : SamePair v f s) :
    hasMovingZero K (conormalBundle A.C.cartier) A.markAtThree := by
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
  change hasMovingZero K _ (A.G.ideal.comap A.C.ideal.subschemeι)
  rw [b]
  exact actual_moving_zero p h d A.genusF

end
end EPI.Incidence.Coble.TwoWeights.Applications

/-! The moving-zero witness with all four ranks and the general section on precisely the geometric generic branch from Proposition 2.1 -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image hiding pull
open EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom)
open EPI.Incidence.Coble.LineScheme (pull opposite)
open EPI.Incidence.Coble.FiberEquation (oldLine)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.MarkLine (Points)
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

open EPI.Incidence.Coble.ProjCoordinates (single)
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve

open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.Torsion EPI.Leading EPI.PolynomialJet
open EPI.Incidence.Coble.FiberEquation (center)
open EPI.Incidence.Coble.MarkLine (directionMap linear)

open EPI.Incidence.Coble.ModifiedCentre (Old seam swiftStrict gentleStrict)
variable [CharZero K] [IsAlgClosed K]
variable {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ BlowCenter.Surface W}
open EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.RulingPoint (Diagram)

open EPI.Incidence.Coble.SpecialUnion (oldIdeal swiftJoin gentleJoin)

open EPI.Incidence.Coble.Thickness (SmoothingData diskMap)

open EPI.Incidence.Coble.CurveEuler


open EPI.Incidence.Coble.SectionCurve (Numerical)

open EPI.Incidence.Coble.MarkedSmooth (MarkedConclusion marked_conclusion marked_base deformations)
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K} {μ : Geometric K}


open TwoWeights.Applications EPI.Directional SmoothingWithArcs

open ActualSecondGeometry EPI.Elliptic.MarkedCubic
open Thickness (baseMap)
attribute [local instance] Hartogs.over baseLaurent geometricAlgebraic
open TwoWeights.Lift (CentralAtlas)
open TwoWeights.BinaryFrame EPI.ActualNormalConnecting

theorem moving_zero_on_original (e : FieldOfDefinition →+* K) :
  ∃ v f s P T, LocalModel e v f s P T ∧
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
      Classified V P y W ∧ AlgebraicMarking e v y W ∧ FullPair (s:=s) (μ:=μ) P V W ∧
      ∃ A : MarkedRows v f s, A.ellipticStatement ∧ A.slowMatches ∧
        A.fixedFast ∧ hasMovingZero (Geometric K) (conormalBundle A.C.cartier) A.markAtThree := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,q,x,d,_⟩ := central_marked_rows e
  let _ := Deform.geometric_charZero K
  refine ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,q,x,d,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,_,_,p,_⟩ := h
  exact A.moving_zero_witness r p.pair

end
end EPI.Incidence.Coble.AlgebraicGerm
