import BiranIIOriginalSecondPhysicalSelectedSchematicCentralUnion
import BiranIINativeOriginalSelectedFormalPrimeComponentRoster
import BiranIIOriginalFirstCenterRelativeGlued
import BiranIIOriginalSurfaceAffineLabel

/-! Original II Prop2.1 literal full selected DNC schematic union,
transported to the canonical prime residue field of the same formal
trait. The actual old and every actual inner ideal are fixed on one
selected central cut before every component's Picard class. The
chosen scalar residue is identified by the original mark, not
reselected or inferred from support equality. -/
namespace BiranII.NativeOriginalDncFormalPrimeRoster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry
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

theorem actual_native_original_dnc_formal_prime_roster
    [IsAlgClosed k] [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hEtale : Etale (E.ι ≫ mu t))
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E)
    (hProper : IsProper Pu)
    (hCoordinates : ∀ i : ι, ∃ coord : MvPolynomial (Fin 2) k →ₐ[k] A i,
      (RingHom.ker (AlgHom.toRingHom (ρi i)) =
        Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) ∧
      Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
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
      ∀ (_hReg : ∀ (a : Σ i, Marks i) (n : ℕ),
        IsLeftRegular (Ideal.Quotient.mk ((J2 a) ^ n) (τV a)))
        (_hCut : ∀ a : Σ i, Marks i,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι),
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
              ∀ C : Zk.IdealSheafData,
                ∃ v : (C.comap w.hom).subscheme ≅ C.subscheme,
                  v.hom ≫ C.subschemeι = (C.comap w.hom).subschemeι ≫ w.hom ∧
                  v.hom ≫ C.subschemeι ≫ rZ =
                    (C.comap w.hom).subschemeι ≫ rP ≫ Spec.map (CommRingCat.ofHom e.toRingHom) ∧
                  ∀ A : LineBundleClass G.obj,
                    LineBundleClass.pullback v.hom (LineBundleClass.pullback (C.subschemeι ≫ z) A) =
                      LineBundleClass.pullback ((C.comap w.hom).subschemeι ≫ jP ≫ jA) A := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC g sZero F fBase fCut L
    U₀ W₀ B inc cV J2 τV JB B₀ f qB Gr P₀ proj₀ c Jv I₀ hReg hCut α hα hPoint l hl
    fZ Zk a z rZ Iold Iinner pG jA pA kP aP ZP jP rP
  obtain ⟨α₀,_hg₀,hPoint₀,hSelectedUnion⟩ :=
    actual_original_second_selected_residue_schematic_central_union
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hEtale hs hProper hCoordinates
      V hOwn hOther hReg hCut
  let _ : IsClosedImmersion (Spec.map jC) :=
    IsClosedImmersion.spec_of_surjective jC Ideal.Quotient.mk_surjective
  let _ : Mono (sZero ≫ E.ι) := by
    change Mono ((Spec.map jC ≫ E.toScheme.isoSpec.inv) ≫ E.ι)
    infer_instance
  have hSame : α₀ = α := Spec.map_injective
    ((cancel_mono (sZero ≫ E.ι)).mp (hPoint₀.trans hPoint.symm))
  subst α₀
  obtain ⟨_hOpen,hUnion⟩ := hSelectedUnion
  have hU : Iold ⊓ (⨅ i, Iinner i) = ⊥ := hUnion
  refine ⟨hU,?_⟩
  obtain ⟨e,w,he,hAlg,hW,hGround,hPrime,hComp⟩ :=
    actual_native_original_selected_formal_prime_component_roster k G.toFirst pE K sZero L
      α l hl Iold Iinner hU
  refine ⟨e,w,he,hAlg,hW,hGround,hPrime,?_⟩
  intro IPrime
  refine ⟨?_,hComp⟩
  apply le_antisymm ?_ bot_le
  calc
    _ ≤ Iold.comap w.hom ⊓ (⨅ i, (Iinner i).comap w.hom) := by
      apply le_inf
      · exact iInf_le IPrime none
      · exact le_iInf (fun i => iInf_le IPrime (some i))
    _ = _ := hPrime

end
end BiranII.NativeOriginalDncFormalPrimeRoster
