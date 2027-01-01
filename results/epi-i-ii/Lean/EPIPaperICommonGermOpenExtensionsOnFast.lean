import EPIPaperICommonGermOrdinaryMovingZero
import EPIPaperICommonSymmetricExtensionSpace

/-! The moving-zero open and ordinary survivor jets at the same points on the original strict transform -/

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
/-! The dense extension open on the actual degree-67 component with its marked point -/
variable (A) [CharZero K] [IsAlgClosed K]

theorem MarkedRows.dense_extensions (c : Crossing.One v 67 f 6 s O) (z : SamePair v f s) :
    let _ := A.integralF
    onCurveOpen K fun q => q (closedPoint K) ∉ A.markAtThree.support ∧
      GeneralExtension K (conormalBundle A.C.cartier) (A.markAtThree^3) q := by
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
  change onCurveOpen K fun q => q (closedPoint K) ∉ (A.G.ideal.comap A.C.ideal.subschemeι).support ∧
    GeneralExtension K (conormalBundle A.C.cartier) ((A.G.ideal.comap A.C.ideal.subschemeι)^3) q
  rw [b]
  exact extension_open p h A.genusF d
end

section
/-! A fixed finite exceptional set of slow values for the entire extension open -/
theorem MarkedRows.PointedFast.directions_of_moving
    (w : MovingRow K (conormalBundle A.C.cartier) (A.markAtThree^3) b.pole.x R)
    (d : saturatedSections (R.E ⊗ b.cut.sheaf)) : b.directions R := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  exact directions_of_two (M:=conormalBundle A.C.cartier) b.germ b.cartier b.pole _ R.i R.p
    (w.pair b.cartier d)

variable (A)

def MarkedRows.extensionsOff (T : Finset K) : Prop :=
  ∀ {Q : Fin 2 → K} (b : A.PointedFast Q), eval Q s ∉ T →
    b.pole.x (closedPoint K) ∉ A.markAtThree.support ∧
      GeneralExtension K (conormalBundle A.C.cartier) (A.markAtThree^3) b.pole.x

theorem MarkedRows.extensions_off_values [CharZero K] [IsAlgClosed K]
    (c : Crossing.One v 67 f 6 s O) (z : SamePair v f s) :
    ∃ T : Finset K, A.extensionsOff T := by
  let _ := A.integralF
  exact A.pole_values (A.dense_extensions c z)
end

section
/-! One point ordinary for any prescribed survivor space and admitting the full extension open -/
variable (A)
theorem MarkedRows.ordinary_with_extensions [CharZero K] [IsAlgClosed K] [Infinite K]
    [FiniteDimensional K U] (k : U ≤ A.survivingOnFast N D P z)
    (n : ¬ f ∣ s) (pr : Prime f) (p : MarkedMeet.Crossing v f s O)
    (g : Bin K) (ng : res f g ≠ 0) (T : Finset K) {B : Finset K} (h : A.extensionsOff B) :
    ∃ (j : U →ₗ[K] Coord f), Function.Injective j ∧
      A.readsSurvivors (EPI.Mixed.residual D P) U j ∧
      ∃ (Q : Fin 2 → K), (∀ l, Q ≠ markCoordinate (v l)) ∧ Q ≠ O ∧
        eval Q f = 0 ∧ eval Q s ≠ 0 ∧ eval Q g ≠ 0 ∧ eval Q s ∉ T ∧
        ∃ b : A.PointedFast Q, b.germ.HasParameter ∧
          Function.Injective (initialJets (b.ρ.toLinearMap.comp j) (finrank K U)) ∧
          GeneralExtension K (conormalBundle A.C.cartier) (A.markAtThree^3) b.pole.x := by
  classical
  obtain ⟨j,i,c,Q,r,u,t,w,e,y,b,l,o⟩ := A.select_ordinary U N k n pr p g ng (T ∪ B)
  rw [Finset.mem_union,not_or] at y
  exact ⟨j,i,c,Q,r,u,t,w,e,y.1,b,l,o,(h b y.2).2⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications

/-! Ten-dimensional extension opens on the original geometric generic fibre -/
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

theorem general_extensions_on_original (e : FieldOfDefinition →+* K) :
  ∃ v f s P T, LocalModel e v f s P T ∧
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
      Classified V P y W ∧ AlgebraicMarking e v y W ∧ FullPair (s:=s) (μ:=μ) P V W ∧
      ∃ A : MarkedRows v f s, A.ellipticStatement ∧ A.slowMatches ∧
        A.fixedFast ∧ ∃ B : Finset (Geometric K), A.extensionsOff B := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,q,x,d,_⟩ := central_marked_rows e
  let _ := Deform.geometric_charZero K
  refine ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,q,x,d,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,_,_,p,_⟩ := h
  exact A.extensions_off_values r p.pair

end
end EPI.Incidence.Coble.AlgebraicGerm
