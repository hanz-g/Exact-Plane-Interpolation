import BiranIIOriginalPhysicalSelectedFamilyResiduePacket

/-! Choose the affine charts and residues on the fixed graph data, then choose each vertical
lift vE over its selected α. Preserve regularity, properness, flatness and integrality for this
family. -/
namespace BiranII.OriginalPhysicalSelectedFamilyResiduePacket.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))
local notation "tauι" i:arg h:arg => (Proj.awayι (Gri i) (reesAlgebra.monomialDegreeOne h)
  (reesAlgebra.monomialDegreeOne_mem_grade h) (by decide : 0 < (1 : ℕ)))

open BiranII.OriginalFirstGluedPhysicalTauChart
open BiranII.OriginalNativePrunedReesRestriction

local notation "chart" => (originalFirstGluedPhysicalTauChart (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

local notation "Hn" i:arg => (Ideal.affineBlowup (Jb i)
  (Polynomial.X : Polynomial (A i)) (Localization.Away (Polynomial.X : Polynomial (A i))))
local notation "Nn" i:arg d:arg => (Localization.Away
  (algebraMap (Polynomial (A i)) (Hn i) (Polynomial.C d)))
local notation "toNative" i:arg hx:arg d:arg =>
  (originalNativePrunedReesRestriction (Jb i) d hx)


open BiranII.OriginalGluedPrunedTauParameter BiranII.OriginalGluedPrunedTauParameterLeg
open BiranII.OriginalGluedPrunedTauOpen BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open BiranII.OriginalNativePrunedTauRatioCartesian BiranII.OriginalRatioPlaneBaseChange


open BiranII.OriginalGluedPrunedTauRelativeRectangle
open BiranII.OriginalGluedPrunedTauRelativeLift

open BiranII.OriginalGluedPrunedTauRelativeProjections
open BiranII.OriginalPrunedTauNativeRelativeMarkedLift
open BiranII.OriginalNativePrunedMarkedLift
open BiranII.OriginalNativePrunedMarkGluedComparison
open BiranII.OriginalFirstGluedGraphArrow


open BiranII.OriginalPrunedTauRelativeSameMarkedSection
open BiranII.OriginalGluedPrunedTauRelativeCartesianOpen
open BiranII.OriginalNativePrunedTauRatioEtale
open BiranII.OriginalNativeRatioSelectedMarkedGraph
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.SelectedEtaleGraphPullback

universe w'
variable {Marks : ι → Type w'}

local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))

local notation "roster" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalPhysicalSelectedNativeRatioGraph

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)

open BiranII.OriginalPhysicalSelectedRatioRosterBranches
open BiranII.OriginalFirstPhysicalSelectedPrincipalAffines
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "markOn" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "good" => (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalPhysicalSelectedRatioCommonPrincipal
open BiranII.OriginalPhysicalSelectedRatioRosterEtaleVerticalLabels BiranII.OriginalFirstPhysicalSelectedVerticalChart
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalFirstPhysicalSecondSelectedAffineEtale BiranII.OriginalPrincipalChartPhiEtale
open BiranII.OriginalFirstPhysicalSecondSelectedGraphCenterReadback
open BiranII.OriginalFirstPhysicalSecondOwnGraphIdeal
open BiranII.OriginalFirstPhysicalSecondAffineRees BiranII.OriginalFirstPhysicalSecondOwnMarkSplit
open BiranII.OriginalPrincipalRatioGraph

open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalSecondCenterOwnAffinesCover
open BiranII.OriginalFirstPhysicalSecondSelectedGraphTauRegular

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalPhysicalCommonPrincipalEtaleVerticalSecondReesInput
open BiranII.OriginalSecondSelectedVerticalRosterIntegral
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalSecondRelativeGlueBase BiranII.SecondRelativeReesFixedDiagram
open BiranII.OriginalSecondRelativeReesPhysicalCharts BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalPhysicalSamePrincipalSelectedRoster BiranII.OriginalPreprunedUnitDenominator
open BiranII.OriginalPhysicalCommonGraphSetup BiranII.OriginalPhysicalSamePrincipalPreprunedRoster
open BiranII.OriginalFirstRelativeProperEtale
open BiranII.OriginalPhysicalSelectedFamilyFromAffineMarks
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondPhysicalFamilyProper BiranII.OriginalSecondPhysicalFamilyFlat
theorem literal_actual_original_physical_selected_family_residue_packet
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (dir : (Σ i, Marks i) → Fin 2 → k)
    (R : CommRingCat.{u}) (β : CommRingCat.of (Polynomial k) ⟶ R)
    (r : R ⟶ CommRingCat.of k)
    (b : ∀ a : Σ i, Marks i, CommRingCat.of (A a.1) ⟶ R) :
    let _ : Algebra k R := (β.hom.comp Polynomial.C).toAlgebra
    let t : R := β.hom Polynomial.X
    ∀ (h0 : Spec.map r ≫ mu t = parameterZero (k := k))
      (M : ∀ i, Marks i → Entry i t r.hom)
      (_hTail :
        IsProper Pu ∧ Etale (Spec.map β) ∧ Spec.map β = mu t ∧ Etale (mu t) ∧
          IsLeftRegular t ∧ β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)) ∧
          (∀ z : k, r.hom (algebraMap k R z) = z) ∧
          (∀ a : Σ i, Marks i, (M a.1 a.2).graph = Polynomial.eval₂RingHom (b a).hom t) ∧
          (∀ (a : Σ i, Marks i) (j : Fin 2),
            (M a.1 a.2).graph (Polynomial.C (coord a.1 (MvPolynomial.X j))) =
              (M a.1 a.2).graph Polynomial.X * algebraMap k R (dir a j)) ∧
        ∃ e : Γ(Spec R,⊤),
          let D : (physicalSecondReesBase R).Opens := (Spec R).basicOpen e
          Spec.map r (⊥ : PrimeSpectrum k) ∈ D ∧ D ≤ good t r.hom M h0 ∧
            let S : Scheme.{u} := physicalSecondReesBase R
            let X₀ : Scheme.{u} := pullback Pu (mu t)
            let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
            ∃ δ : R,
              let E : (physicalSecondReesBase R).Opens := PrimeSpectrum.basicOpen δ
              let inc : E.toScheme ⟶ S := E.ι
              let X' : Scheme.{u} := pullback pX inc
              ∃ _hED : E ≤ D, r.hom δ ≠ 0 ∧
                ∃ hAff : IsAffineOpen E,
                  let _ : IsAffine E.toScheme := hAff
                  ∃ V' : (Σ i, Marks i) → X'.affineOpens,
                    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
                    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
                    let J : X'.IdealSheafData := Jcenter t r.hom M E
                    let Off : X'.Opens := ⟨(J.support : Set ↥X')ᶜ, J.support.isClosed.isOpen_compl⟩
                    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := markOn t r.hom M E
                    let pE : X' ⟶ E.toScheme := pullback.snd pX inc
                    let JC : Ideal C := Ideal.span ({uE t} : Set C)
                    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
                    let jC : C ⟶ K := ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K)
                      (Ideal.Quotient.mk JC)
                    let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
                    let q₀ := pullback.fst Pu (mu t)
                    let c := pullback.fst pX inc ≫ q₀
                    let m₀ := pullback.fst Pu (parameterZero (k := k))
                    let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
                      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                      (hI := hI) (avoid := avoid) (owns := owns)
                    ∃ (hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V' a).val)
                      (_hForeign : ∀ a b, b ≠ a →
                        Disjoint ((V' a).val : Set ↥X') (Set.range (qE b))),
                      (Off ⊔ (⨆ a, (V' a).val) = ⊤) ∧
                      (∀ a b, a ≠ b → (V' a).val ⊓ (V' b).val ≤ Off) ∧
                      (∀ a : Σ i, Marks i,
                        let B : CommRingCat.{u} := Γ(X', (V' a).val)
                        let axis : Fin 2 → C := fun b => uE (algebraMap k R (dir a b))
                        let ev : CommRingCat.of (MvPolynomial (Fin 2) C) ⟶ C :=
                          secondOwnGraphEvaluation C axis
                        let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
                          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                          (hI := hI) (avoid := avoid) (owns := owns) t r.hom M E (V' a)
                        let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
                          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                          (hI := hI) (avoid := avoid) (owns := owns) t E (V' a)
                        (∃ φ : MvPolynomial (Fin 2) C →+* B,
                          IsPullback (Spec.map ((qE a).appLE (V' a).val ⊤ (hOwn a))) (Spec.map (𝟙 C))
                            (Spec.map (CommRingCat.ofHom φ)) (Spec.map ev) ∧
                          J2 = (RingHom.ker ev.hom).map φ ∧
                          φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = cV.hom ∧ φ.Etale ∧ φ.Flat) ∧
                        (∀ n : ℕ, IsLeftRegular (Ideal.Quotient.mk (J2 ^ n) (cV.hom (uE t)))) ∧
                        (pullback.fst pE sZero).ker.comap (V' a).val.ι =
                          (((pullback.fst y (p a.1) ≫ m₀).ker).comap c).comap (V' a).val.ι) ∧
                      Etale (E.ι ≫ mu t) ∧
                      Spec.map (CommRingCat.ofHom r.hom) (⊥ : PrimeSpectrum k) ∈ E ∧
                      E ≤ good t r.hom M h0 ∧
                      let U : (Σ i, Marks i) → X'.Opens := fun a => (V' a).val
                      let W : X'.Opens := originalSecondRelativeOffOpen
                        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                        (hI := hI) (avoid := avoid) (owns := owns) t r.hom M E
                      let DD : ReesChartData U W := originalSecondRelativePhysicalReesChartData
                        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                        (hI := hI) (avoid := avoid) (owns := owns) t r.hom M E V'
                      let G : GluedSecondRees DD := originalSecondRelativeReesBlowup
                        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                        (hI := hI) (avoid := avoid) (owns := owns) t r.hom M h0 E V' hOwn _hForeign
                      let F : Scheme.{u} := pullback pE sZero
                      let fCut : F ⟶ X' := pullback.fst pE sZero
                      let fBase : F ⟶ Spec K := pullback.snd pE sZero
                      let gK : CommRingCat.of k ⟶ K :=
                        ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
                          ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
                      let Jv (i : ι) : X'.IdealSheafData := ((pullback.fst y (p i) ≫ m₀).ker).comap c
                      ∃ α : K ⟶ CommRingCat.of k,
                        gK ≫ α = 𝟙 (CommRingCat.of k) ∧
                        Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r.hom) ∧
                        IsOpenImmersion (Spec.map α) ∧ Flat (Spec.map α) ∧
                        let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
                          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                          (hI := hI) (avoid := avoid) (owns := owns) t r.hom M h0 E V' hOwn _hForeign
                        let fZ := L.toFirstZero ≫ fBase
                        let _Zk : Scheme.{u} := pullback fZ (Spec.map α)
                        let rZ := pullback.snd fZ (Spec.map α)
                        IsProper (G.toFirst ≫ pE) ∧ IsProper fZ ∧
                          Flat (G.toFirst ≫ pE) ∧ Flat ((G.toFirst ≫ pE) ≫ (E.ι ≫ mu t)) ∧
                          IsProper rZ ∧
                        ∀ i : ι,
                          let Vbase : Scheme.{u} := (Jv i).subscheme
                          let eV : Vbase ⟶ X' := (Jv i).subschemeι
                          let JG := (Jv i).comap G.toFirst
                          let bV : JG.subscheme ⟶ Vbase :=
                            ((Jv i).comapIso G.toFirst).hom ≫ pullback.snd G.toFirst eV
                          let Jcent : Vbase.IdealSheafData := J.comap eV
                          ∃ vE : Vbase ⟶ F, vE ≫ fCut = eV ∧
                            let fE : Vbase ⟶ Spec K := vE ≫ fBase
                            let Esel : Scheme.{u} := pullback fE (Spec.map α)
                            let Bsel : Scheme.{u} := pullback (bV ≫ fE) (Spec.map α)
                            let eSel : Esel ⟶ Vbase := pullback.fst fE (Spec.map α)
                            let Dsel : Esel.IdealSheafData := Jcent.comap eSel
                            IsIntegral Esel ∧ (Dsel.support.compl : Set ↥Esel).Nonempty ∧ IsIntegral Bsel),
    Nonempty (Σ' (_hBase : IsProper Pu ∧ Etale (Spec.map β) ∧ Spec.map β = mu t ∧ Etale (mu t) ∧
          IsLeftRegular t ∧ β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)) ∧
          (∀ z : k, r.hom (algebraMap k R z) = z) ∧
          (∀ a : Σ i, Marks i, (M a.1 a.2).graph = Polynomial.eval₂RingHom (b a).hom t) ∧
          (∀ (a : Σ i, Marks i) (j : Fin 2),
            (M a.1 a.2).graph (Polynomial.C (coord a.1 (MvPolynomial.X j))) =
              (M a.1 a.2).graph Polynomial.X * algebraMap k R (dir a j))),
        Σ' e : Γ(Spec R,⊤),
          let D : (physicalSecondReesBase R).Opens := (Spec R).basicOpen e
          Σ' (_hD : Spec.map r (⊥ : PrimeSpectrum k) ∈ D ∧ D ≤ good t r.hom M h0),
            let S : Scheme.{u} := physicalSecondReesBase R
            let X₀ : Scheme.{u} := pullback Pu (mu t)
            let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
            Σ' δ : R,
              let E : (physicalSecondReesBase R).Opens := PrimeSpectrum.basicOpen δ
              let inc : E.toScheme ⟶ S := E.ι
              let X' : Scheme.{u} := pullback pX inc
              Σ' (_hPrincipal : E ≤ D ∧ r.hom δ ≠ 0),
                Σ' hAff : IsAffineOpen E,
                  let _ : IsAffine E.toScheme := hAff
                  Σ' V' : (Σ i, Marks i) → X'.affineOpens,
                    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
                    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
                    let J : X'.IdealSheafData := Jcenter t r.hom M E
                    let Off : X'.Opens := ⟨(J.support : Set ↥X')ᶜ, J.support.isClosed.isOpen_compl⟩
                    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := markOn t r.hom M E
                    let pE : X' ⟶ E.toScheme := pullback.snd pX inc
                    let JC : Ideal C := Ideal.span ({uE t} : Set C)
                    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
                    let jC : C ⟶ K := ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K)
                      (Ideal.Quotient.mk JC)
                    let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
                    let q₀ := pullback.fst Pu (mu t)
                    let c := pullback.fst pX inc ≫ q₀
                    let m₀ := pullback.fst Pu (parameterZero (k := k))
                    let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
                      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                      (hI := hI) (avoid := avoid) (owns := owns)
                    Σ' (hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V' a).val)
                      (_hForeign : ∀ a b, b ≠ a →
                        Disjoint ((V' a).val : Set ↥X') (Set.range (qE b))),
                      Σ' (_hRoster : (Off ⊔ (⨆ a, (V' a).val) = ⊤) ∧
                      (∀ a b, a ≠ b → (V' a).val ⊓ (V' b).val ≤ Off) ∧
                      (∀ a : Σ i, Marks i,
                        let B : CommRingCat.{u} := Γ(X', (V' a).val)
                        let axis : Fin 2 → C := fun b => uE (algebraMap k R (dir a b))
                        let ev : CommRingCat.of (MvPolynomial (Fin 2) C) ⟶ C :=
                          secondOwnGraphEvaluation C axis
                        let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
                          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                          (hI := hI) (avoid := avoid) (owns := owns) t r.hom M E (V' a)
                        let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
                          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                          (hI := hI) (avoid := avoid) (owns := owns) t E (V' a)
                        (∃ φ : MvPolynomial (Fin 2) C →+* B,
                          IsPullback (Spec.map ((qE a).appLE (V' a).val ⊤ (hOwn a))) (Spec.map (𝟙 C))
                            (Spec.map (CommRingCat.ofHom φ)) (Spec.map ev) ∧
                          J2 = (RingHom.ker ev.hom).map φ ∧
                          φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = cV.hom ∧ φ.Etale ∧ φ.Flat) ∧
                        (∀ n : ℕ, IsLeftRegular (Ideal.Quotient.mk (J2 ^ n) (cV.hom (uE t)))) ∧
                        (pullback.fst pE sZero).ker.comap (V' a).val.ι =
                          (((pullback.fst y (p a.1) ≫ m₀).ker).comap c).comap (V' a).val.ι) ∧
                      Etale (E.ι ≫ mu t) ∧
                      Spec.map (CommRingCat.ofHom r.hom) (⊥ : PrimeSpectrum k) ∈ E ∧
                      E ≤ good t r.hom M h0),
                      let U : (Σ i, Marks i) → X'.Opens := fun a => (V' a).val
                      let W : X'.Opens := originalSecondRelativeOffOpen
                        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                        (hI := hI) (avoid := avoid) (owns := owns) t r.hom M E
                      let DD : ReesChartData U W := originalSecondRelativePhysicalReesChartData
                        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                        (hI := hI) (avoid := avoid) (owns := owns) t r.hom M E V'
                      let G : GluedSecondRees DD := originalSecondRelativeReesBlowup
                        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                        (hI := hI) (avoid := avoid) (owns := owns) t r.hom M h0 E V' hOwn _hForeign
                      let F : Scheme.{u} := pullback pE sZero
                      let fCut : F ⟶ X' := pullback.fst pE sZero
                      let fBase : F ⟶ Spec K := pullback.snd pE sZero
                      let gK : CommRingCat.of k ⟶ K :=
                        ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
                          ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
                      let Jv (i : ι) : X'.IdealSheafData := ((pullback.fst y (p i) ≫ m₀).ker).comap c
                      Σ' α : K ⟶ CommRingCat.of k,
                        Σ' (_hAlpha : gK ≫ α = 𝟙 (CommRingCat.of k) ∧
                        Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r.hom) ∧
                        IsOpenImmersion (Spec.map α) ∧ Flat (Spec.map α)),
                        let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
                          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                          (hI := hI) (avoid := avoid) (owns := owns) t r.hom M h0 E V' hOwn _hForeign
                        let fZ := L.toFirstZero ≫ fBase
                        let _Zk : Scheme.{u} := pullback fZ (Spec.map α)
                        let rZ := pullback.snd fZ (Spec.map α)
                        Σ' (_hFamily : IsProper (G.toFirst ≫ pE) ∧ IsProper fZ ∧
                          Flat (G.toFirst ≫ pE) ∧ Flat ((G.toFirst ≫ pE) ≫ (E.ι ≫ mu t)) ∧
                          IsProper rZ),
                        let Vbase (i : ι) : Scheme.{u} := (Jv i).subscheme
                        let eV (i : ι) : Vbase i ⟶ X' := (Jv i).subschemeι
                        let JG (i : ι) := (Jv i).comap G.toFirst
                        let bV (i : ι) : (JG i).subscheme ⟶ Vbase i :=
                          ((Jv i).comapIso G.toFirst).hom ≫ pullback.snd G.toFirst (eV i)
                        let Jcent (i : ι) : (Vbase i).IdealSheafData := J.comap (eV i)
                        Σ' (vE : ∀ i, Vbase i ⟶ F),
                          (∀ i, vE i ≫ fCut = eV i) ∧
                          ∀ i : ι,
                            let fE : Vbase i ⟶ Spec K := vE i ≫ fBase
                            let Esel : Scheme.{u} := pullback fE (Spec.map α)
                            let Bsel : Scheme.{u} := pullback (bV i ≫ fE) (Spec.map α)
                            let eSel : Esel ⟶ Vbase i := pullback.fst fE (Spec.map α)
                            let Dsel : Esel.IdealSheafData := (Jcent i).comap eSel
                            IsIntegral Esel ∧ (Dsel.support.compl : Set ↥Esel).Nonempty ∧ IsIntegral Bsel) :=
  BiranII.OriginalPhysicalSelectedFamilyResiduePacket.actual_original_physical_selected_family_residue_packet
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) coord dir R β r b

end
end BiranII.OriginalPhysicalSelectedFamilyResiduePacket.Literal
