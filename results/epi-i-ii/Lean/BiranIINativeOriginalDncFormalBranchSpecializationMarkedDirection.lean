import BiranIINativeOriginalDncPrimeBranchRoster
import BiranIINativeOriginalSecondFormalProperGenericProjective
import Mathlib.RingTheory.PowerSeries.Inverse
import BiranIINativeDncPrimeBranchSpecialization
import BiranIINativeOriginalDncPrimeModelRoster
import BiranIINativeOriginalDncFormalPrimeRoster
import BiranIINativeOriginalDncOuterRealClass
import BiranIINativeOriginalDncInnerCentralRealClass
import BiranIINativeRealDncDetectorReadback
import BiranIIOriginalFirstCenterRelativeGlued
import BiranIIOriginalSurfaceAffineLabel
import BiranIINativeOriginalDncPrimeBranchRosterMarkedDirection

/-! Original II Prop2.1 actual complete prime component model roster.
Use one original selected schematic cut and one formal prime residue
isomorphism. Its none component is exactly the original marked old
blowup; each some i component is the original canonical selected
plane with its own actual labelled marks and official blowup. All
relative real classes and detectors are read on precisely these
same models before any specialization curve is chosen. -/
namespace BiranII.NativeOriginalDncFormalBranchSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry BigOperators TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

variable (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))



local notation "good" => (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalFirstPhysicalSecondAffineRees

open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondOwnAffineReesOffCenterIso BiranII.OpenChartOffSupportSeam

open BiranII.OriginalSecondOwnAffineOffCenterCartesian
open BiranII.OriginalSecondRelativeGlueBase
open BiranII.SecondRelativeReesFixedDiagram

open BiranII.OriginalSecondRelativeReesPhysicalCharts
open BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalPointedCoordinateGraph

open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks

open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondOwnAffineParameterZeroChart
open BiranII.OriginalSecondOwnAffineReesParameterCutGraded
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open BiranII.SecondReesPhysicalCutCoverCore
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedChart
open BiranII.OriginalSecondRelativeReesPhysicalCutOffChart
open BiranII.OriginalSecondCenterPhysicalParameterZeroCover

open BiranII.OriginalFirstPrebaseStrictSurfaceImage BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalSurfaceAffineLabel
open BiranII.SecondCutSchematicUnionOpenTest BiranII.SecondCutMarkedVerticalIdealZero
open BiranII.OriginalFirstPhysicalFiniteUnionAmbientReadback

local notation "Zb" => (BiranII.OriginalFirstCenterRelativeGlued.originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "za" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu za)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "strictI" => (originalFirstPrebaseStrictSurfaceImageIdeal (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

open BiranII.OriginalSecondPhysicalSchematicCentralUnion BiranII.OriginalSelectedParameterZeroResidueFlat
open BiranII.FiniteIdealSheafOpenCover


open BiranII.OriginalSecondPhysicalSelectedSchematicCentralUnion
open BiranII.NativeOriginalSelectedFormalPrimeComponentRoster
open IsLocalRing AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass


open BiranII.NativeOriginalDncFormalPrimeRoster
open BiranII.NativeOriginalDncOuterRealClass BiranII.NativeOriginalDncInnerCentralRealClass
open BiranII.NativeRealDncDetectorReadback BiranII.NativeRealPicardCurveReadback
open BiranII.OriginalFirstPrebaseExceptionalFibre BiranII.OriginalFirstPlaneCoordinateWitness
local notation "proj₁" => (BiranII.OriginalFirstCenterRelativeGlued.originalFirstGluedToProduct
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.NativeDncPrimeBranchSpecialization
open BiranII.NativeOriginalDncPrimeModelRoster

open BiranII.NativeOriginalDncPrimeBranchRoster
open BiranII.NativeOriginalSecondFormalProperGenericProjective
open BiranII.NativeGeometricGenericMarkedModelNefDetectors

theorem actual_native_original_dnc_formal_branch_specialization_with_direction
    [IsAlgClosed k] [Finite (Σ i, Marks i)] [IsIntegral Y] [SmoothOfRelativeDimension 2 π] [IsProper π]
    (hY : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      Y.IsProjectiveOver k)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hGood : E ≤ good t r M h0)
    (hEtale : Etale (E.ι ≫ mu t))
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E)
    (hProper : IsProper Pu)
    (coord : ∀ i : ι, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEta : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i))))) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    ∀ V : (Σ i, Marks i) → X'.affineOpens,
      let U : (Σ i, Marks i) → X'.Opens := fun a => (V a).val
      let W : X'.Opens := originalSecondRelativeOffOpen
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E
      let D : ReesChartData U W := originalSecondRelativePhysicalReesChartData
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V

      let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
      ∀ (hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
        (hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
      let G : GluedSecondRees D := originalSecondRelativeReesBlowup
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
      let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
      let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
      let JC : Ideal C := Ideal.span ({uE t} : Set C)
      let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
      let jC : C ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk JC)
      let g : CommRingCat.of k ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
          ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
      let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
      let F : Scheme.{u} := pullback pE sZero
      let fBase : F ⟶ Spec K := pullback.snd pE sZero
      let fCut : F ⟶ X' := pullback.fst pE sZero
      let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let _U₀ : (Σ i, Marks i) → F.Opens := fun a => fCut ⁻¹ᵁ U a
      let _W₀ : F.Opens := fCut ⁻¹ᵁ W
      let B : (Σ i, Marks i) → CommRingCat.{u} := fun a => Γ(X', U a)
      let _inc : ∀ a, Spec (B a) ⟶ X' :=
        fun a => (show IsAffineOpen (U a) from (V a).property).fromSpec
      let cV : ∀ a, C ⟶ B a := fun a => originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E (V a)
      let J2 : ∀ a, Ideal (B a) := fun a => originalFirstPhysicalSecondAffineIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let τV : ∀ a, B a := fun a => (cV a).hom (uE t)
      let JB : ∀ a, Ideal (B a) := fun a => Ideal.span ({τV a} : Set (B a))
      let B₀ : (Σ i, Marks i) → CommRingCat.{u} := fun a => CommRingCat.of (B a ⧸ JB a)
      let f : ∀ a, B a →+* B₀ a := fun a => Ideal.Quotient.mk (JB a)
      let _qB : ∀ a, B a ⟶ B₀ a := fun a =>
        ConcreteCategory.ofHom (C := CommRingCat) (X := B a) (Y := B₀ a) (f a)
      let _Gr : ∀ a, grade (J2 a) →+*ᵍ grade ((J2 a).map (f a)) := fun a =>
        actualOriginalSecondOwnAffineReesParameterCutGraded (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let _P₀ : (Σ i, Marks i) → Scheme.{u} := fun a => Proj (grade ((J2 a).map (f a)))
      let _proj₀ : ∀ a, _P₀ a ⟶ Spec (B₀ a) :=
        fun a => Proj.toSpecCoeff (R := B₀ a) (grade ((J2 a).map (f a)))
      let c : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Jv (i : ι) : X'.IdealSheafData := (emb i).ker.comap c
      let I₀ : F.IdealSheafData := (strictI).comap (fCut ≫ c)
      let Vgen (i : ι) : (Zb).IdealSheafData :=
        ((BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
          (π := π) (p := p) (hbase := hbase) i).ker).comap proj₁
      let Hgen (a : Σ i, Marks i) : G.obj.IdealSheafData := (qE a).ker.comap G.toFirst
      let qV : G.obj ⟶ Zb := G.toFirst ≫ c
      let fY : G.obj ⟶ Y := qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
      ∀ (_hReg : ∀ (a : Σ i, Marks i) (n : ℕ),
        IsLeftRegular (Ideal.Quotient.mk ((J2 a) ^ n) (τV a)))
        (_hCut : ∀ a : Σ i, Marks i,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι)
        (hV : ∀ i, (Vgen i).IsEffectiveCartier) (hH : ∀ a, (Hgen a).IsEffectiveCartier),
        ∀ (α : K ⟶ CommRingCat.of k) (hα : g ≫ α = 𝟙 (CommRingCat.of k))
          (hPoint : Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r))
          (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
          (hl : Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k)) ≫ l =
              Spec.map α ≫ sZero),
            let fZ := L.toFirstZero ≫ fBase
            let Zk : Scheme.{u} := pullback fZ (Spec.map α)
            let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
            let _z := a ≫ L.toTotal
            let _rZ := pullback.snd fZ (Spec.map α)
            let Iold : Zk.IdealSheafData := (I₀.comap L.toFirstZero).comap a
            let Iinner (i : ι) : Zk.IdealSheafData :=
              (((Jv i).comap G.toFirst).comap L.toTotal).comap a
            let pG := G.toFirst ≫ pE
            let jA := pullback.fst pG l
            let pA := pullback.snd pG l
            let kP := (maximalIdeal (PowerSeries k)).ResidueField
            let aP := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) kP))
            let ZP := pullback pA aP
            let jP := pullback.fst pA aP
            let rP := pullback.snd pA aP
            ∀ (dir : (Σ i, Marks i) → Fin 2 → k)
              (_hGraphs : ∀ a, ∃ φ : MvPolynomial (Fin 2) C →+* Γ(X',(V a).val),
                J2 a = (RingHom.ker (MvPolynomial.eval
                  (fun j => uE (algebraMap k R (dir a j))))).map φ ∧ φ.Etale),
            let hRoster := BiranII.NativeOriginalDncPrimeBranchRoster.actual_native_original_dnc_prime_branch_roster_with_direction
              (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
              (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hGood hEtale hs hProper coord hKer hEta
              V hOwn hOther _hReg _hCut hV hH α hα hPoint l hl
            let e : k ≃+* kP := Classical.choose hRoster.2
            let hE := Classical.choose_spec hRoster.2
            let w : ZP ≅ Zk := Classical.choose hE
            let hW := Classical.choose_spec hE
            let IPrime : Option ι → ZP.IdealSheafData := fun
              | none => Iold.comap w.hom
              | some i => (Iinner i).comap w.hom
            let _hOption : (⨅ b, IPrime b) = ⊥ := hW.2.2.2.2.2.1
            let _ : Fintype ι := Fintype.ofFinite ι
            let _ : Fintype (Σ i, Marks i) := Fintype.ofFinite (Σ i, Marks i)
            let Drel (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : (Σ i, Marks i) → ℝ) :
                  NativeRealPic G.obj := nativeRealPicPullback fY D₀ +
                (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (mk (hH a).toInvertibleSheaf)) +
                ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul
                  (LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf))
            let jPrime (b : Option ι) : (IPrime b).subscheme ⟶ G.obj :=
              (IPrime b).subschemeι ≫ jP ≫ jA
            let rPrime (b : Option ι) : (IPrime b).subscheme ⟶ Spec (CommRingCat.of k) :=
              (IPrime b).subschemeι ≫ rP ≫ Spec.map (CommRingCat.ofHom e.toRingHom)
            let HClass : (Σ i, Marks i) → LineBundleClass G.obj :=
              fun a => mk (hH a).toInvertibleSheaf
            let hBranch := hW.2.2.2.2.2.2
            let branch : ∀ b, NativeDncPrimeBranch k (jPrime b) (rPrime b) fY Drel HClass b :=
              Classical.choose hBranch
            let _hExactOriginalMarkedProvenance := Classical.choose_spec hBranch
            ∀ (Fη Kη : Type u) [Field Fη] [Algebra (PowerSeries k) Fη]
              [IsFractionRing (PowerSeries k) Fη] [CharZero Fη]
              [Field Kη] [Algebra Fη Kη] [Algebra.IsAlgebraic Fη Kη],
              let aF := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) Fη))
              let aFK := Spec.map (CommRingCat.ofHom (algebraMap Fη Kη))
              let jK := pullback.fst (pullback.snd pA aF) aFK ≫ pullback.fst pA aF
              let pK := pullback.snd (pullback.snd pA aF) aFK
              ∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : (Σ i, Marks i) → ℝ),
                (∀ b, ActualNativeRealClosedCurveTest k (branch b).ground ((branch b).classAt D₀ nV nH)
                  (fun x => 0 ≤ x)) →
                ∀ (J : (pullback (pullback.snd pA aF) aFK).IdealSheafData)
                  [IsIntegral J.subscheme] (_hDim : topologicalKrullDim J.subscheme = 1),
                  let pJ := J.subschemeι ≫ pK
                  ∃ (hPJ : IsProper pJ) (hDJ : RelativeDimensionLE 1 pJ),
                    letI : J.subscheme.Over (Spec (CommRingCat.of Kη)) := ⟨pJ⟩
                    letI : IsProper (J.subscheme ↘ Spec (CommRingCat.of Kη)) := hPJ
                    letI : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of Kη)) := hDJ
                    let D := nativeRealPicPullback jA (Drel D₀ nV nH)
                    0 ≤ nativeRealCurveDegree Kη (J.subschemeι ≫ jK) D ∧
                    (ActualNativeRealClosedCurveTest k (branch none).ground ((branch none).classAt D₀ nV nH)
                      (fun x => 0 < x) →
                      nativeRealCurveDegree Kη (J.subschemeι ≫ jK) D = 0 →
                      ∀ A : NativeRealPic Y,
                        nativeRealCurveDegree Kη (J.subschemeι ≫ jK)
                          (nativeRealPicPullback jA (nativeRealPicPullback fY A)) = 0) ∧
                    (∀ i : ι,
                      ActualNativeRealClosedCurveTest k (branch (some i)).ground
                        ((branch (some i)).classAt D₀ nV nH) (fun x => 0 < x) →
                      nativeRealCurveDegree Kη (J.subschemeι ≫ jK) D = 0 →
                      ∀ a : Marks i,
                        nativeRealCurveDegree Kη (J.subschemeι ≫ jK)
                          (nativeRealPicPullback jA
                            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (HClass ⟨i,a⟩))) = 0) := by
  classical
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC g sZero F fBase fCut L
    U₀ W₀ B inc cV J2 τV JB B₀ f qB Gr P₀ proj₀ c Jv I₀ Vgen Hgen qV fY
    hReg hCut hV hH α hα hPoint l hl
    fZ Zk a z rZ Iold Iinner pG jA pA kP aP ZP jP rP dir hGraphs
    hRoster e hE w hW IPrime hOption ftI ftS Drel jPrime rPrime HClass hBranch branch hProv
    Fη Kη _ _ _ _ _ _ _ aF aFK jK pK D₀ nV nH hNef J hIntJ hDim pJ
  let _ : Fintype ι := ftI
  let _ : Fintype (Σ i, Marks i) := ftS
  have hFormal := actual_native_original_second_formal_proper_generic_projective
    (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
    (hI := hI) (avoid := avoid) (owns := owns) hY coord hEta t r M h0 E l dir
    V hOwn hOther hGraphs
  let _ : IsProper pA := hFormal.2.1
  let _ : IsAlgClosed (ResidueField (PowerSeries k)) :=
    IsAlgClosed.of_ringEquiv k (ResidueField (PowerSeries k))
      (PowerSeries.residueFieldOfPowerSeries (k := k)).symm
  exact actual_native_dnc_prime_branch_specialization
    (PowerSeries k) Fη Kη pA jA fY (hFormal.2.2 Fη) J (le_of_eq hDim) IPrime hOption k e
    Drel HClass branch D₀ nV nH hNef

end
end BiranII.NativeOriginalDncFormalBranchSpecialization
