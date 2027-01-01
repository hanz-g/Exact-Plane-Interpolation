import EPIPaperICommonGermMovingZeroOnOriginal
import EPIPaperICommonSymmetricOpenMatchedExtension
import EPIPaperICommonApplicationSelectOrdinarySurvivors

/-! One finite exception set on the original marked curve and simultaneous ordinary jets for any surviving system -/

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

section
/-! A pole on the strict transform determines its two plane coordinates -/
open IsLocalRing

theorem MarkedRows.PointedFast.equal_plane_point {Q' : Fin 2 → K} (b' : A.PointedFast Q')
    (h : b.pole.x (closedPoint K) = b'.pole.x (closedPoint K)) : Q = Q' := by
  have a := congrArg (A.C.ideal.subschemeι ≫ BlowCenter.down (coordsOf v)) h
  change (centre K ≫ (b.arc.g ≫ A.C.ideal.subschemeι ≫ BlowCenter.down (coordsOf v)))
      (closedPoint K) =
    (centre K ≫ (b'.arc.g ≫ A.C.ideal.subschemeι ≫ BlowCenter.down (coordsOf v)))
      (closedPoint K) at a
  rw [b.special,b'.special] at a
  let x := Spec.map (CommRingCat.ofHom (algebraMap K K)) (closedPoint K)
  funext i
  by_contra n
  have d : ProjectiveMarks.Apart Q Q' :=
    ⟨i,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm n))⟩
  exact Set.disjoint_left.mp (ProjectiveMarks.disjoint d)
    (show markedPoint Q x ∈ Set.range (markedPoint Q) from ⟨x,rfl⟩) ⟨x,a.symm⟩
end

section
/-! A dense-open condition on the actual curve excludes only finitely many values in the plane test -/
open IsLocalRing

variable (A)

theorem MarkedRows.pole_values {F : (SpecOf K ⟶ A.C.ideal.subscheme) → Prop}
    (w : let _ := A.integralF; onCurveOpen K F) :
    ∃ T : Finset K, ∀ {Q : Fin 2 → K} (b : A.PointedFast Q), eval Q s ∉ T → F b.pole.x := by
  classical
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  let D : Set A.C.ideal.subscheme := {x | ¬ ∀ q : SpecOf K ⟶ A.C.ideal.subscheme,
    q ≫ (A.C.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _ → q (closedPoint K) = x → F q}
  have fD : D.Finite := w.cofinite
  let V := fun x : A.C.ideal.subscheme =>
    {y : K | ∃ (Q : Fin 2 → K) (b : A.PointedFast Q),
      b.pole.x (closedPoint K) = x ∧ eval Q s = y}
  have fV (x : A.C.ideal.subscheme) : (V x).Subsingleton := by
    rintro _ ⟨Q,b,z,rfl⟩ _ ⟨Q',b',z',rfl⟩
    exact congrArg (fun q => eval q s) (b.equal_plane_point b' (z.trans z'.symm))
  have fin := fD.biUnion fun x _ => (fV x).finite
  refine ⟨fin.toFinset,?_⟩
  intro Q b h
  by_contra bad
  have z : b.pole.x (closedPoint K) ∈ D := fun g => bad (g b.pole.x b.over rfl)
  exact h (fin.mem_toFinset.mpr (Set.mem_biUnion z ⟨Q,b,rfl,rfl⟩))
end

section
/-! The dense open of moving zeros on the strict transform marked by the actual slow curve -/
variable (A) [CharZero K] [IsAlgClosed K]


theorem MarkedRows.dense_moving_zero (c : Crossing.One v 67 f 6 s O) (z : SamePair v f s) :
    let _ := A.integralF
    onCurveOpen K (goodPoint (conormalBundle A.C.cartier) A.markAtThree) := by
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
  change onCurveOpen K (goodPoint (conormalBundle A.C.cartier) (A.G.ideal.comap A.C.ideal.subschemeι))
  rw [b]
  exact general_test_point p h d A.genusF
end

section
/-! Pass from the witness at this ordinary point to the directional pencil -/
open IsLocalRing

theorem MarkedRows.PointedFast.directions_of_pass
    (w : PassesAt (conormalBundle A.C.cartier) A.markAtThree b.pole.x R)
    (d : saturatedSections (R.E ⊗ b.cut.sheaf)) : b.directions R := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  exact directions_of_two (M:=conormalBundle A.C.cartier) b.germ b.cartier b.pole _ R.i R.p
    (w.pair b.cartier d)
end

section
/-! One finite exceptional set works simultaneously for every pointed parametrization on the strict transform -/
open IsLocalRing

variable (A)

def MarkedRows.offValues (T : Finset K) : Prop :=
  ∀ {Q : Fin 2 → K} (b : A.PointedFast Q), eval Q s ∉ T →
    b.pole.x (closedPoint K) ∉ A.markAtThree.support ∧
    ∃ R : A.C.rows, PassesAt (conormalBundle A.C.cartier) A.markAtThree b.pole.x R ∧
      (saturatedSections (R.E ⊗ b.cut.sheaf) → b.directions R)

theorem MarkedRows.pencils_off_values [CharZero K] [IsAlgClosed K]
    (c : Crossing.One v 67 f 6 s O) (z : SamePair v f s) :
    ∃ T : Finset K, A.offValues T := by
  let _ := A.integralF
  obtain ⟨T,h⟩ := A.pole_values (A.dense_moving_zero c z)
  refine ⟨T,?_⟩
  intro Q b w
  obtain ⟨_,n,R,k⟩ := h b w
  exact ⟨n,R,k,b.directions_of_pass R k⟩
end

section
/-! Select an ordinary point for a prescribed survivor space and a moving pencil at that same point -/
open IsLocalRing

variable (A)
theorem MarkedRows.ordinary_with_moving_zero [CharZero K] [IsAlgClosed K] [Infinite K]
    [FiniteDimensional K U] (k : U ≤ A.survivingOnFast N D P z)
    (n : ¬ f ∣ s) (pr : Prime f) (p : MarkedMeet.Crossing v f s O)
    (g : Bin K) (ng : res f g ≠ 0) (T : Finset K) {B : Finset K} (h : A.offValues B) :
    ∃ (j : U →ₗ[K] Coord f), Function.Injective j ∧
      A.readsSurvivors (EPI.Mixed.residual D P) U j ∧
      ∃ (Q : Fin 2 → K), (∀ l, Q ≠ markCoordinate (v l)) ∧ Q ≠ O ∧
        eval Q f = 0 ∧ eval Q s ≠ 0 ∧ eval Q g ≠ 0 ∧ eval Q s ∉ T ∧
        ∃ b : A.PointedFast Q, b.germ.HasParameter ∧
          Function.Injective (initialJets (b.ρ.toLinearMap.comp j) (finrank K U)) ∧
          ∃ R : A.C.rows, PassesAt (conormalBundle A.C.cartier) A.markAtThree b.pole.x R ∧
            (saturatedSections (R.E ⊗ b.cut.sheaf) → b.directions R) := by
  classical
  obtain ⟨j,i,c,Q,r,u,t,w,e,y,b,l,o⟩ := A.select_ordinary U N k n pr p g ng (T ∪ B)
  rw [Finset.mem_union,not_or] at y
  exact ⟨j,i,c,Q,r,u,t,w,e,y.1,b,l,o,(h b y.2).2⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications

/-! A single finite exceptional set on the original marked generic fibre -/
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


theorem open_poles_on_original (e : FieldOfDefinition →+* K) :
  ∃ v f s P T, LocalModel e v f s P T ∧
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
      Classified V P y W ∧ AlgebraicMarking e v y W ∧ FullPair (s:=s) (μ:=μ) P V W ∧
      ∃ A : MarkedRows v f s, A.ellipticStatement ∧ A.slowMatches ∧
        A.fixedFast ∧ ∃ B : Finset (Geometric K), A.offValues B := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,q,x,d,_⟩ := central_marked_rows e
  let _ := Deform.geometric_charZero K
  refine ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,q,x,d,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,_,_,p,_⟩ := h
  exact A.pencils_off_values r p.pair

end
end EPI.Incidence.Coble.AlgebraicGerm
