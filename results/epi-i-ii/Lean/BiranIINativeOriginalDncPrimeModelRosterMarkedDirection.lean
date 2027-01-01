import BiranIINativeOriginalDncFormalPrimeRoster
import BiranIINativeOriginalDncOuterRealClass
import BiranIINativeOriginalDncInnerCentralRealClass
import BiranIINativeRealDncDetectorReadback
import BiranIIOriginalFirstCenterRelativeGlued
import BiranIIOriginalSurfaceAffineLabel
import BiranIINativeOriginalDncInnerCentralRealClassMarkedDirection

/-! Original II Prop2.1 actual complete prime component model roster.
Use one original selected schematic cut and one formal prime residue
isomorphism. Its none component is exactly the original marked old
blowup; each some i component is the original canonical selected
plane with its own actual labelled marks and official blowup. All
relative real classes and detectors are read on precisely these
same models before any specialization curve is chosen. -/
namespace BiranII.NativeOriginalDncPrimeModelRoster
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

theorem actual_native_original_dnc_prime_model_roster_with_direction
    [IsAlgClosed k] [Finite (Σ i, Marks i)] [IsIntegral Y] [SmoothOfRelativeDimension 2 π] [IsProper π]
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
        ∀ (α : K ⟶ CommRingCat.of k),
          g ≫ α = 𝟙 (CommRingCat.of k) →
          Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r) →
          ∀ (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme),
            Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k)) ≫ l =
              Spec.map α ≫ sZero →
            let fZ := L.toFirstZero ≫ fBase
            let Zk : Scheme.{u} := pullback fZ (Spec.map α)
            let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
            let z := a ≫ L.toTotal
            let rZ := pullback.snd fZ (Spec.map α)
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
            Iold ⊓ (⨅ i, Iinner i) = ⊥ ∧
            ∃ (e : k ≃+* kP) (w : ZP ≅ Zk),
              e.toRingHom.comp (PowerSeries.constantCoeff : PowerSeries k →+* k) =
                algebraMap (PowerSeries k) kP ∧
              IsAlgClosed kP ∧
              w.hom ≫ z = jP ≫ jA ∧
              w.hom ≫ rZ = rP ≫ Spec.map (CommRingCat.ofHom e.toRingHom) ∧
              Iold.comap w.hom ⊓ (⨅ i, (Iinner i).comap w.hom) = ⊥ ∧
              let IPrime : Option ι → ZP.IdealSheafData := fun
                | none => Iold.comap w.hom
                | some i => (Iinner i).comap w.hom
              (⨅ b, IPrime b) = ⊥ ∧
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
              let Jold : Y.IdealSheafData := ⨅ i, (p i).ker
              let βold := Jold.blowupToBase
              ∃ (hCartOld : ∀ i, ((p i).ker.comap βold).IsEffectiveCartier)
                (eOld : (IPrime none).subscheme ≅ Jold.blowup),
                eOld.hom ≫ βold = jPrime none ≫ fY ∧
                eOld.hom ≫ βold ≫ π = rPrime none ∧
                (∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : (Σ i, Marks i) → ℝ),
                  nativeRealPicPullback (jPrime none) (Drel D₀ nV nH) =
                    nativeRealPicPullback eOld.hom
                      (nativeRealPicPullback βold D₀ +
                        ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (mk (hCartOld i).toInvertibleSheaf))) ∧
                (∀ a : Σ i, Marks i, nativeRealPicPullback (jPrime none)
                  ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk (hH a).toInvertibleSheaf)) = 0) ∧
                ∀ i : ι,
                  let _ : Finite (Marks i) := Finite.of_injective
                    (fun a => (⟨i,a⟩ : Σ j, Marks j)) (by
                      intro a b h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
                  let _ : Fintype (Marks i) := Fintype.ofFinite (Marks i)
                  ∃ (vE : (Jv i).subscheme ⟶ F) (_hvE : vE ≫ fCut = (Jv i).subschemeι),
                    let fE := vE ≫ fBase
                    let Esel := pullback fE (Spec.map α)
                    let eSel := pullback.fst fE (Spec.map α)
                    let rE := pullback.snd fE (Spec.map α)
                    let Jcent := (Jcenter t r M E).comap (Jv i).subschemeι
                    let Dsel := Jcent.comap eSel
                    let Ei := pullback uY (p i)
                    let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
                    let PPlane := Proj PP
                    ∃ (lE : (Jv i).subscheme ⟶ Ei) (eP : Ei ≅ PPlane)
                      (wPlane : Esel ≅ PPlane)
                      (hTw : ∀ n : ℤ, TauCeti.SheafOfModules.IsInvertible
                        (R := PPlane.ringCatSheaf) (Proj.twistingSheaf PP n))
                      (mSel : Marks i → (Spec (CommRingCat.of k) ⟶ Esel))
                      (hCart : ∀ a, ((mSel a).ker.comap Dsel.blowupToBase).IsEffectiveCartier)
                      (eInner : (IPrime (some i)).subscheme ≅ Dsel.blowup),
                      OriginalFirstPlaneCoordinates
                        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                        (hI := hI) (avoid := avoid) (owns := owns) i (coord i) (hKer i) eP ∧
                      wPlane.hom = (eSel ≫ lE) ≫ eP.hom ∧
                      wPlane.hom ≫ Proj.toSpecCoeff (R := k) PP = rE ∧
                      (∀ a : Marks i, mSel a ≫ (wPlane.hom ≫ (BiranII.OriginalTauFirstPlaneLabels.tauFirstPlaneIso k).hom) =
                        Spec.map (CommRingCat.ofHom (MvPolynomial.eval (BiranII.OriginalEntryCanonicalMarkedDirection.originalEntryResidueDirection
                          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                          (hI := hI) (avoid := avoid) (owns := owns) i t r (M i a) (coord i) (hKer i)))) ≫
                            EPIPaperI.CriticalProjectiveX0WeightFrame.xZeroParameterization k) ∧
                      (∀ a, mSel a ≫ rE = 𝟙 (Spec (CommRingCat.of k))) ∧
                      (∀ a, mSel a ≫ eSel ≫ (Jv i).subschemeι =
                        (Spec.map α ≫ sZero) ≫ qE ⟨i,a⟩) ∧
                      Function.Injective (fun a : Marks i => mSel a (⊥ : PrimeSpectrum k)) ∧
                      Dsel = (⨅ a, (mSel a).ker) ∧
                      eInner.hom ≫ Dsel.blowupToBase ≫ wPlane.hom ≫
                        Proj.toSpecCoeff (R := k) PP = rPrime (some i) ∧
                      (∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : (Σ i, Marks i) → ℝ),
                        nativeRealPicPullback (jPrime (some i)) (Drel D₀ nV nH) =
                          nativeRealPicPullback eInner.hom
                            (nativeRealPicPullback (Dsel.blowupToBase ≫ wPlane.hom)
                              (nV i ⊗ₜ[ℤ] Additive.ofMul
                                (mk (⟨Proj.twistingSheaf PP 1,hTw 1⟩ : InvertibleSheaf PPlane))) +
                              ∑ a : Marks i, nH ⟨i,a⟩ ⊗ₜ[ℤ] Additive.ofMul (mk (hCart a).toInvertibleSheaf))) ∧
                      (∀ D₀ : NativeRealPic Y,
                        nativeRealPicPullback (jPrime (some i)) (nativeRealPicPullback fY D₀) = 0) ∧
                      (∀ a : Σ j, Marks j, a.1 ≠ i →
                        nativeRealPicPullback (jPrime (some i))
                          ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk (hH a).toInvertibleSheaf)) = 0) := by
  classical
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC g sZero F fBase fCut L
    U₀ W₀ B inc cV J2 τV JB B₀ f qB Gr P₀ proj₀ c Jv I₀ Vgen Hgen qV fY
    hReg hCut hV hH α hα hPoint l hl
    fZ Zk a z rZ Iold Iinner pG jA pA kP aP ZP jP rP
  have hCoordinates (i : ι) :
      ∃ d : MvPolynomial (Fin 2) k →ₐ[k] A i,
        RingHom.ker (AlgHom.toRingHom (ρi i)) =
          Ideal.span (Set.range fun a : Fin 2 => d (MvPolynomial.X a)) ∧
        Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom d))) :=
    ⟨coord i,hKer i,hEta i⟩
  obtain ⟨hU,e,w,he,hAlg,hW,hGround,hPrime,hOption,hComponent⟩ :=
    actual_native_original_dnc_formal_prime_roster
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hEtale hs hProper hCoordinates
      V hOwn hOther hReg hCut α hα hPoint l hl
  refine ⟨hU,e,w,he,hAlg,hW,hGround,hPrime,?_⟩
  intro IPrime
  refine ⟨hOption,?_⟩
  intro ftI ftS Drel jPrime rPrime Jold βold
  let _ : Fintype ι := ftI
  let _ : Fintype (Σ i, Marks i) := ftS
  have hAmb (C₀ : Zk.IdealSheafData)
      (v₀ : (C₀.comap w.hom).subscheme ≅ C₀.subscheme)
      (hv : v₀.hom ≫ C₀.subschemeι = (C₀.comap w.hom).subschemeι ≫ w.hom) :
      v₀.hom ≫ (C₀.subschemeι ≫ z) = (C₀.comap w.hom).subschemeι ≫ jP ≫ jA := by
    calc
      _ = (v₀.hom ≫ C₀.subschemeι) ≫ z := (Category.assoc _ _ _).symm
      _ = ((C₀.comap w.hom).subschemeι ≫ w.hom) ≫ z :=
        congrArg (fun g : (C₀.comap w.hom).subscheme ⟶ Zk => g ≫ z) hv
      _ = (C₀.comap w.hom).subschemeι ≫ (w.hom ≫ z) := Category.assoc _ _ _
      _ = _ := congrArg (fun g : ZP ⟶ G.obj => (C₀.comap w.hom).subschemeι ≫ g) hW
  have hTransfer {X : Scheme.{u}} (C₀ : Zk.IdealSheafData)
      (v₀ : (C₀.comap w.hom).subscheme ≅ C₀.subscheme)
      (hv : v₀.hom ≫ C₀.subschemeι = (C₀.comap w.hom).subschemeι ≫ w.hom)
      (e₀ : C₀.subscheme ≅ X) (A₀ : NativeRealPic G.obj) (B₀ : NativeRealPic X)
      (hEq : nativeRealPicPullback (C₀.subschemeι ≫ z) A₀ = nativeRealPicPullback e₀.hom B₀) :
      nativeRealPicPullback ((C₀.comap w.hom).subschemeι ≫ jP ≫ jA) A₀ =
        nativeRealPicPullback (v₀ ≪≫ e₀).hom B₀ := by
    calc
      _ = nativeRealPicPullback (v₀.hom ≫ (C₀.subschemeι ≫ z)) A₀ :=
        congrArg (fun g : (C₀.comap w.hom).subscheme ⟶ G.obj => nativeRealPicPullback g A₀)
          (hAmb C₀ v₀ hv).symm
      _ = nativeRealPicPullback v₀.hom (nativeRealPicPullback (C₀.subschemeι ≫ z) A₀) :=
        congrArg (fun L : NativeRealPic G.obj →ₗ[ℝ] NativeRealPic (C₀.comap w.hom).subscheme => L A₀)
          (actual_native_real_pic_pullback_comp v₀.hom (C₀.subschemeι ≫ z))
      _ = nativeRealPicPullback v₀.hom (nativeRealPicPullback e₀.hom B₀) :=
        congrArg (nativeRealPicPullback v₀.hom) hEq
      _ = _ :=
        (congrArg (fun L : NativeRealPic X →ₗ[ℝ] NativeRealPic (C₀.comap w.hom).subscheme => L B₀)
          (actual_native_real_pic_pullback_comp v₀.hom e₀.hom)).symm
  have hGroundTransfer {X : Scheme.{u}} (C₀ : Zk.IdealSheafData)
      (v₀ : (C₀.comap w.hom).subscheme ≅ C₀.subscheme)
      (e₀ : C₀.subscheme ≅ X) (qModel : X ⟶ Spec (CommRingCat.of k))
      (hv : v₀.hom ≫ C₀.subschemeι ≫ rZ =
        (C₀.comap w.hom).subschemeι ≫ rP ≫ Spec.map (CommRingCat.ofHom e.toRingHom))
      (he₀ : e₀.hom ≫ qModel = C₀.subschemeι ≫ rZ) :
      (v₀ ≪≫ e₀).hom ≫ qModel =
        (C₀.comap w.hom).subschemeι ≫ rP ≫ Spec.map (CommRingCat.ofHom e.toRingHom) := by
    calc
      _ = v₀.hom ≫ (e₀.hom ≫ qModel) := Category.assoc _ _ _
      _ = v₀.hom ≫ (C₀.subschemeι ≫ rZ) :=
        congrArg (fun g : C₀.subscheme ⟶ Spec (CommRingCat.of k) => v₀.hom ≫ g) he₀
      _ = _ := hv
  obtain ⟨hCartOld,e₀,hOldBase,hOldGround,hOldClass⟩ :=
    actual_native_original_dnc_outer_real_class
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEta t r M h0 E
      V hOwn hOther α hα hV hH
  obtain ⟨vOld,hVOld,hVOldGround,_hVOldClass⟩ := hComponent Iold
  let eOld : (IPrime none).subscheme ≅ Jold.blowup := vOld ≪≫ e₀
  have hBaseOld : eOld.hom ≫ βold = jPrime none ≫ fY := by
    calc
      _ = vOld.hom ≫ (e₀.hom ≫ βold) := Category.assoc _ _ _
      _ = vOld.hom ≫ ((Iold.subschemeι ≫ z) ≫ fY) :=
        congrArg (fun g : Iold.subscheme ⟶ Y => vOld.hom ≫ g) hOldBase
      _ = (vOld.hom ≫ (Iold.subschemeι ≫ z)) ≫ fY := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun g : (IPrime none).subscheme ⟶ G.obj => g ≫ fY)
        (hAmb Iold vOld hVOld)
  have hGroundOld : eOld.hom ≫ βold ≫ π = rPrime none :=
    hGroundTransfer Iold vOld e₀ (βold ≫ π) hVOldGround hOldGround
  have hClassOld (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : (Σ i, Marks i) → ℝ) :
      nativeRealPicPullback (jPrime none) (Drel D₀ nV nH) =
        nativeRealPicPullback eOld.hom
          (nativeRealPicPullback βold D₀ +
            ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (mk (hCartOld i).toInvertibleSheaf)) :=
    hTransfer Iold vOld hVOld e₀ _ _ (hOldClass D₀ nV nH).1
  have hDetOld := actual_native_outer_horizontal_detector_zero (jPrime none) eOld fY βold
    (fun i => LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf))
    (fun i => mk (hCartOld i).toInvertibleSheaf) (fun a => mk (hH a).toInvertibleSheaf) hClassOld
  refine ⟨hCartOld,eOld,hBaseOld,hGroundOld,hClassOld,hDetOld,?_⟩
  intro i finiteMarks ftM
  let _ : Finite (Marks i) := finiteMarks
  let _ : Fintype (Marks i) := ftM
  obtain ⟨vE,mZero,mOwn,lE,eP,hTw,hvE,hZero,hOwnMark,hCentre,hCanon,_hEPGround,_hRead,hInner⟩ :=
    BiranII.NativeOriginalDncInnerCentralRealClass.actual_native_original_dnc_inner_central_real_class_with_direction
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E hGood i hEtale hs
      (coord i) (hKer i) (hEta i) V hOwn hOther (fun a n => hReg ⟨i,a⟩ n) hCut hV hH
  refine ⟨vE,hvE,?_⟩
  intro fE Esel eSel rE Jcent Dsel Ei PP PPlane
  obtain ⟨bSel,mSel,eNative,wPlane,eB,hCart,_hOpen,_hFlat,_HS,_hBSGround,hMarks,hD,_hProj,
    hDistinct,hwPlane,hPlaneGround,hDirection,_hAmbientB,_hBGround,hCentGround,hInnerClass⟩ :=
    hInner α hα hPoint
  let eCent : (Iinner i).subscheme ≅ Dsel.blowup := eB.symm ≪≫ eNative
  obtain ⟨vInner,hVInner,hVInnerGround,_hVInnerClass⟩ := hComponent (Iinner i)
  let eInner : (IPrime (some i)).subscheme ≅ Dsel.blowup := vInner ≪≫ eCent
  have hGroundInner : eInner.hom ≫ Dsel.blowupToBase ≫ wPlane.hom ≫
      Proj.toSpecCoeff (R := k) PP = rPrime (some i) :=
    hGroundTransfer (Iinner i) vInner eCent
      (Dsel.blowupToBase ≫ wPlane.hom ≫ Proj.toSpecCoeff (R := k) PP)
      hVInnerGround hCentGround
  have hOwnX (a : Marks i) : mOwn a ≫ (Jv i).subschemeι = sZero ≫ qE ⟨i,a⟩ := by
    calc
      _ = mOwn a ≫ (vE ≫ fCut) :=
        congrArg (fun g : (Jv i).subscheme ⟶ X' => mOwn a ≫ g) hvE.symm
      _ = (mOwn a ≫ vE) ≫ fCut := (Category.assoc _ _ _).symm
      _ = mZero ⟨i,a⟩ ≫ fCut :=
        congrArg (fun g : Spec K ⟶ F => g ≫ fCut) (hOwnMark a).1
      _ = _ := (hZero ⟨i,a⟩).1.w
  have hMarkOriginal (a : Marks i) :
      mSel a ≫ eSel ≫ (Jv i).subschemeι = (Spec.map α ≫ sZero) ≫ qE ⟨i,a⟩ := by
    calc
      _ = (mSel a ≫ eSel) ≫ (Jv i).subschemeι := (Category.assoc _ _ _).symm
      _ = (Spec.map α ≫ mOwn a) ≫ (Jv i).subschemeι :=
        congrArg (fun g : Spec (CommRingCat.of k) ⟶ (Jv i).subscheme => g ≫ (Jv i).subschemeι)
          (hMarks a).1.w
      _ = Spec.map α ≫ (mOwn a ≫ (Jv i).subschemeι) := Category.assoc _ _ _
      _ = Spec.map α ≫ (sZero ≫ qE ⟨i,a⟩) :=
        congrArg (fun g : Spec K ⟶ X' => Spec.map α ≫ g) (hOwnX a)
      _ = _ := (Category.assoc _ _ _).symm
  have hClassInner (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : (Σ i, Marks i) → ℝ) :
      nativeRealPicPullback (jPrime (some i)) (Drel D₀ nV nH) =
        nativeRealPicPullback eInner.hom
          (nativeRealPicPullback (Dsel.blowupToBase ≫ wPlane.hom)
            (nV i ⊗ₜ[ℤ] Additive.ofMul
              (mk (⟨Proj.twistingSheaf PP 1,hTw 1⟩ : InvertibleSheaf PPlane))) +
            ∑ a : Marks i, nH ⟨i,a⟩ ⊗ₜ[ℤ] Additive.ofMul (mk (hCart a).toInvertibleSheaf)) :=
    hTransfer (Iinner i) vInner hVInner eCent _ _ (hInnerClass D₀ nV nH).1
  obtain ⟨hDetBase,hDetForeign⟩ :=
    actual_native_inner_base_and_foreign_horizontal_detectors_zero i (jPrime (some i)) eInner
      fY (Dsel.blowupToBase ≫ wPlane.hom)
      (fun i => LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf))
      (mk (⟨Proj.twistingSheaf PP 1,hTw 1⟩ : InvertibleSheaf PPlane))
      (fun a => mk (hH a).toInvertibleSheaf) (fun a => mk (hCart a).toInvertibleSheaf) hClassInner
  exact ⟨lE,eP,wPlane,hTw,mSel,hCart,eInner,hCanon,hwPlane,hPlaneGround,hDirection,
    fun a => (hMarks a).2.1,hMarkOriginal,hDistinct,hD,hGroundInner,hClassInner,hDetBase,hDetForeign⟩

end
end BiranII.NativeOriginalDncPrimeModelRoster
