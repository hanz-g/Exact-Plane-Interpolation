import BiranIIOriginalSecondPhysicalVerticalCanonicalFactorInputs
import BiranIIOriginalFirstPrebaseExceptionalFibre
import BiranIIOriginalFirstPlaneCoordinateWitness
import BiranIINativePullbackTrivialOnFrame
import EPIThickeningCentralDivisor
import BiranIINativeOfficialOrdinaryMarkedSignedNormalization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

/-! On the actual preselected inner component, the base class is
trivial at its named original point, and every native vertical
weighted relative class is the pullback of O(n_i) on the actual
canonical plane of that same label. The original plane coordinate
witness and the actual map to the first exceptional fibre are fixed
before every weight using their actual uniqueness. -/
namespace BiranII.NativeOriginalDncInnerVerticalPic
open BiranII.OriginalSecondPhysicalAttachingSeamLift BiranII.OriginalFirstPrebaseAttachingWeightedTrace
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalSecondPhysicalHorizontalWeightedTrace
open BiranII.OriginalSecondPhysicalAttachingSeamScalarBaseChange
open BiranII.OriginalSecondPhysicalHorizontalOffSeam BiranII.OffSupportIdealModule
open BiranII.OriginalSecondCutStrictSurfaceIdentity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry BigOperators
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
open BiranII.OriginalSecondRelativeReesPhysicalCutOffChart
open BiranII.OriginalSecondCenterPhysicalParameterZeroCover


open BiranII.OriginalFirstStrictSurfacePhysicalOffCenter
open BiranII.OriginalSecondRelativeReesPhysicalCutOffIso
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalAbsoluteFirstCenterCover

local notation "z₀" => (BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

open BiranII.OriginalFirstPrebaseExceptionalWeightedTrace
open BiranII.OriginalFirstPhysicalVerticalScalarBaseChange

open BiranII.OriginalSecondPhysicalVerticalCanonicalFactorInputs
open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.NativePullbackTrivialOnFrame
open BiranII.NativeOfficialOrdinaryMarkedSignedNormalization
open EPI.ExtRow.Thickening
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

theorem actual_native_original_dnc_inner_vertical_pic
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))) :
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
      let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
      let F : Scheme.{u} := pullback pE sZero
      let _fCut : F ⟶ X' := pullback.fst pE sZero
      let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Z : Scheme.{u} := pullback Pu z₀
      let m₀ : Z ⟶ Zb := pullback.fst Pu z₀
      let Ei : Scheme.{u} := pullback uY (p i)
      let emb : Ei ⟶ Z := pullback.fst uY (p i)
      let ground : Ei ⟶ Spec (CommRingCat.of k) := pullback.snd uY (p i)
      let Eabs : Ei ⟶ Zb := emb ≫ m₀
      let Jv : X'.IdealSheafData := Eabs.ker.comap c
      let JG : G.obj.IdealSheafData := Jv.comap G.toFirst
      let bV : JG.subscheme ⟶ Jv.subscheme :=
        (Jv.comapIso G.toFirst).hom ≫ pullback.snd G.toFirst Jv.subschemeι
      let Vgen (b : ι) : (Zb).IdealSheafData := (mark b).ker.comap proj
      let qV : G.obj ⟶ Zb := G.toFirst ≫ c
      let fY : G.obj ⟶ Y := qV ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
      let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
      let PPlane : Scheme.{u} := Proj PP
      ∀ (hV : ∀ b, (Vgen b).IsEffectiveCartier),
      ∃ (lE : Jv.subscheme ⟶ Ei) (eP : Ei ≅ PPlane)
        (hTw : ∀ n : ℤ, TauCeti.SheafOfModules.IsInvertible
          (R := PPlane.ringCatSheaf) (Proj.twistingSheaf PP n)),
        OriginalFirstPlaneCoordinates
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP ∧
        eP.hom ≫ Proj.toSpecCoeff (R := k) PP = ground ∧
        JG.subschemeι ≫ qV = (bV ≫ lE) ≫ Eabs ∧
        (∀ C : LineBundleClass Y,
          LineBundleClass.pullback JG.subschemeι (LineBundleClass.pullback fY C) = 1) ∧
        let _ : Fintype ι := Fintype.ofFinite ι
        ∀ nV : ι → ℕ, LineBundleClass.pullback JG.subschemeι
          (LineBundleClass.pullback qV (∏ b, mk (hV b).toInvertibleSheaf ^ (nV b : ℤ))) =
            LineBundleClass.pullback ((bV ≫ lE) ≫ eP.hom)
              (mk (⟨Proj.twistingSheaf PP (nV i : ℤ),hTw (nV i : ℤ)⟩ : InvertibleSheaf PPlane)) := by
  classical
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut c
    Z m₀ Ei emb ground Eabs Jv JG bV Vgen qV fY PP PPlane hV
  let _ : Fintype ι := Fintype.ofFinite ι
  let M₀ : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  obtain ⟨lE,eP,hCanon,hGround,hRead,hBase,_hZero⟩ :=
    actual_original_second_vertical_literal_factor_inputs_canonical
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) M₀ (Finset.univ : Finset ι)
      (fun _ => 0) t r M h0 E i (Finset.mem_univ _) coord hKer hEtale V hOwn hOther
  let xs₀ : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hCover₀ : (⨆ j, Proj.basicOpen PP (xs₀ j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top PP xs₀ (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  let xs : ULift.{u} (Option (Fin 2)) → MvPolynomial (Option (Fin 2)) k := fun j => xs₀ j.down
  have hxs (j : ULift.{u} (Option (Fin 2))) : xs j ∈ PP 1 :=
    MvPolynomial.X_mem_homogeneousSubmodule j.down
  have hCover : (⨆ j, Proj.basicOpen PP (xs j)) = ⊤ :=
    top_unique (hCover₀.ge.trans (iSup_le (fun i => le_iSup
      (fun j : ULift.{u} (Option (Fin 2)) => Proj.basicOpen PP (xs j)) (ULift.up i))))
  have hTw (n : ℤ) : TauCeti.SheafOfModules.IsInvertible
      (R := PPlane.ringCatSheaf) (Proj.twistingSheaf PP n) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top xs hxs hCover n
  refine ⟨lE,eP,hTw,hCanon,hGround,hRead,?_,?_⟩
  · intro B
    obtain ⟨D0,rfl⟩ := LineBundleClass.mk_surjective B
    obtain ⟨eU⟩ := actual_native_point_fibre_trivial (p i) D0.obj (frames_line D0)
    have hPt : LineBundleClass.pullback (p i) (mk D0) = 1 := by
      rw [LineBundleClass.pullback_mk,← LineBundleClass.mk_trivial,LineBundleClass.mk_eq_mk_iff]
      exact ⟨eU ≪≫ (InvertibleSheaf.trivialObjIsoUnit _).symm⟩
    rw [LineBundleClass.pullback_comp,hBase,← LineBundleClass.pullback_comp,hPt,LineBundleClass.pullback_one]
  · intro finiteType nV
    let _ : Fintype ι := finiteType
    let JV : (Zb).IdealSheafData := ∏ b, (Vgen b)^nV b
    let hJV : JV.IsEffectiveCartier := TauCeti.isEffectiveCartier_prod (s := Finset.univ)
      (fun b _ => TauCeti.isEffectiveCartier_pow (hV b) (nV b))
    have hClass : mk hJV.toInvertibleSheaf = ∏ b, mk (hV b).toInvertibleSheaf ^ (nV b : ℤ) :=
      actual_cartier_product_nat_class Vgen hV nV
    obtain ⟨lE',eP',hCanon',_hGround',hRead',_hBase',⟨eV⟩⟩ :=
      actual_original_second_vertical_literal_factor_inputs_canonical
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) M₀ (Finset.univ : Finset ι)
        nV t r M h0 E i (Finset.mem_univ _) coord hKer hEtale V hOwn hOther
    let _ : IsClosedImmersion emb :=
      actual_original_first_prebase_exceptional_fibre_closed
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i
    have hZ : IsClosedImmersion z₀ := by
      change IsClosedImmersion (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))))
      exact IsClosedImmersion.spec_of_surjective _ (fun a => ⟨Polynomial.C a,by simp⟩)
    let _ : IsClosedImmersion m₀ := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (IsPullback.of_hasPullback Pu z₀).flip hZ
    let _ : Mono Eabs := by
      change Mono (emb ≫ m₀)
      infer_instance
    have hA : bV ≫ lE' = bV ≫ lE := (cancel_mono Eabs).mp (hRead'.symm.trans hRead)
    have hP : eP'.hom = eP.hom :=
      actual_original_first_plane_coordinate_witness_unique
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP' eP hCanon' hCanon
    have hComp : (bV ≫ lE') ≫ eP'.hom = (bV ≫ lE) ≫ eP.hom := by rw [hA,hP]
    rw [← hClass,LineBundleClass.pullback_mk,LineBundleClass.pullback_mk,
      LineBundleClass.pullback_mk,LineBundleClass.mk_eq_mk_iff]
    exact ⟨eV ≪≫ (Scheme.Modules.pullbackCongr hComp).app (Proj.twistingSheaf PP (nV i : ℤ))⟩

end
end BiranII.NativeOriginalDncInnerVerticalPic
