import BiranIIOriginalFirstPlaneCoordinateWitness
import BiranIIOriginalSecondPhysicalAttachingFactorTrace

/-! On the genuine second vertical component B_i, the D0 and base twist factors
are transported via the same original E_i and the same original canonical b_V. -/
namespace BiranII.OriginalSecondPhysicalVerticalCanonicalBaseFactorTrace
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

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))




open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalFirstPhysicalSecondAffineRees

open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra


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

theorem actual_original_second_vertical_D0_and_base_twisting_factors_canonical
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (D₀ : Y.Modules) (sV : Finset ι) (weightV : ι → ℕ)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (i : ι) (hi : i ∈ sV)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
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
      let Jw : (Zb).IdealSheafData := ∏ b ∈ sV, ((mark b).ker.comap proj) ^ weightV b
      let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
      let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
      let PPlane : Scheme.{u} := Proj PP
      ∃ (lE : Jv.subscheme ⟶ Ei) (eP : Ei ≅ PPlane),
        BiranII.OriginalFirstPlaneCoordinateWitness.OriginalFirstPlaneCoordinates
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP ∧
        eP.hom ≫ Proj.toSpecCoeff (R := k) PP = ground ∧
        JG.subschemeι ≫ (G.toFirst ≫ c) = (bV ≫ lE) ≫ Eabs ∧
        let a : JG.subscheme ⟶ Ei := bV ≫ lE
        let D := (Scheme.Modules.pullback (JG.subschemeι ≫ ((G.toFirst ≫ c) ≫ toY))).obj D₀
        let H := (Scheme.Modules.pullback (JG.subschemeι ≫ (G.toFirst ≫ c))).obj Jw.sheaf
        let DF := (Scheme.Modules.pullback (a ≫ ground)).obj
          ((Scheme.Modules.pullback (p i)).obj D₀)
        let HT := (Scheme.Modules.pullback (a ≫ eP.hom)).obj
          (Proj.twistingSheaf PP (weightV i : ℤ))
        Nonempty (D ≅ DF) ∧ Nonempty (H ≅ HT) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut c
    Z m₀ Ei emb ground Eabs Jv JG bV Jw toY PP PPlane
  obtain ⟨fZ,jV,lE,_,hZ,hjV,hlE,_⟩ :=
    actual_original_first_physical_vertical_is_label_scalar_base_change
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i
  let eV : Jv.subscheme ⟶ X' := Jv.subschemeι
  have hCart : JG.subschemeι ≫ G.toFirst = bV ≫ eV := by
    rw [← Scheme.IdealSheafData.comapIso_hom_fst Jv G.toFirst]
    exact (Category.assoc _ _ _).trans
      ((congrArg ((Jv.comapIso G.toFirst).hom ≫ ·)
        (pullback.condition (f := G.toFirst) (g := eV))).trans
        (Category.assoc _ _ _).symm)
  have hl : lE ≫ Eabs = eV ≫ c := by
    change lE ≫ (emb ≫ m₀) = eV ≫ c
    exact (Category.assoc lE emb m₀).symm.trans
      ((congrArg (· ≫ m₀) hlE).trans ((Category.assoc jV fZ m₀).trans
        ((congrArg (jV ≫ ·) hZ).trans
          ((Category.assoc jV fCut c).symm.trans (congrArg (· ≫ c) hjV)))))
  let a : JG.subscheme ⟶ Ei := bV ≫ lE
  have hRead : JG.subschemeι ≫ (G.toFirst ≫ c) = a ≫ Eabs :=
    (Category.assoc JG.subschemeι G.toFirst c).symm.trans
      ((congrArg (· ≫ c) hCart).trans ((Category.assoc bV eV c).trans
        ((congrArg (bV ≫ ·) hl.symm).trans (Category.assoc bV lE Eabs).symm)))
  obtain ⟨_b,_hb,eP,_he,hGround,hE,_,⟨eH⟩,_⟩ :=
    actual_original_first_prebase_exceptional_D0_weighted_vertical_trace
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) D₀ sV weightV i hi coord hKer hEtale
  have hD : JG.subschemeι ≫ ((G.toFirst ≫ c) ≫ toY) = (a ≫ ground) ≫ p i :=
    (Category.assoc JG.subschemeι (G.toFirst ≫ c) toY).symm.trans
      ((congrArg (· ≫ toY) hRead).trans ((Category.assoc a Eabs toY).trans
        ((congrArg (a ≫ ·) hE).trans (Category.assoc a ground (p i)).symm)))
  refine ⟨lE,eP,⟨_b,_hb,_he⟩,hGround,hRead,?_⟩
  intro D' H DF HT
  let Tw : PPlane.Modules := Proj.twistingSheaf PP (weightV i : ℤ)
  exact ⟨⟨(Scheme.Modules.pullbackCongr hD).app D₀ ≪≫
      ((Scheme.Modules.pullbackComp (a ≫ ground) (p i)).app D₀).symm⟩,
    ⟨(Scheme.Modules.pullbackCongr hRead).app Jw.sheaf ≪≫
      ((Scheme.Modules.pullbackComp a Eabs).app Jw.sheaf).symm ≪≫
      (Scheme.Modules.pullback a).mapIso eH ≪≫
      (Scheme.Modules.pullbackComp a eP.hom).app Tw⟩⟩

end
end BiranII.OriginalSecondPhysicalVerticalCanonicalBaseFactorTrace
