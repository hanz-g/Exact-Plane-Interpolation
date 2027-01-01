import BiranIIOriginalPhysicalSelectedFamilyFromAffineMarks
import BiranIIOriginalSecondSelectedAttachingPrescribedTopLayer

/-! The one true common principal base, original second center, actual chosen
own affines and their coefficient-wise regularity, all chosen jointly. -/
namespace BiranII.OriginalPhysicalSelectedFamilyWithPrescribedTopLayer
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

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstGluedPhysicalTauChart
open BiranII.OriginalNativePrunedReesRestriction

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
open BiranII.OriginalSecondSelectedAttachingPrescribedTopLayer
open BiranII.NativeAttachingTopLayerComparison
open BiranII.NativeSelectedAttachingDefectComparison BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.OriginalTauFirstPlaneLabels EPIPaperI.CriticalProjectiveX0WeightFrame
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)

/-- All geometric choices are made on one base. The final predicate records
which of the two comparisons is retained at each marked component. -/
abbrev SelectedFamily (finish : Prop → Prop → Prop)
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    (dir : (Σ i, Marks i) → Fin 2 → k)
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (D₀ : Y.Modules) (sV : Finset ι) (weightV : ι → ℕ) : Prop :=
    ∃ (R : CommRingCat.{u}) (β : CommRingCat.of (Polynomial k) ⟶ R) (r : R ⟶ CommRingCat.of k)
      (b : ∀ a : Σ i, Marks i, CommRingCat.of (A a.1) ⟶ R),
      let _ : Algebra k R := (β.hom.comp Polynomial.C).toAlgebra
      let t : R := β.hom Polynomial.X
      ∃ (h0 : Spec.map r ≫ mu t = parameterZero (k := k))
        (M : ∀ i, Marks i → Entry i t r.hom),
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
                            IsIntegral Esel ∧ (Dsel.support.compl : Set ↥Esel).Nonempty ∧ IsIntegral Bsel ∧
                              (i ∈ sV →
                                let _ : Finite (Marks i) := Finite.of_injective
                                  (fun a => (⟨i,a⟩ : Σ j, Marks j)) (by
                                    intro a b h
                                    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
                                let _ : Fintype (Marks i) := Fintype.ofFinite (Marks i)
                                let FOwn : Finset (Marks i) := Finset.univ.filter (fun a =>
                                  (⟨i,a⟩ : Σ j, Marks j) ∈ s)
                                let Z : Scheme.{u} := pullback Pu (parameterZero (k := k))
                                let Ei : Scheme.{u} := pullback y (p i)
                                let Eabs : Ei ⟶ Zb := pullback.fst y (p i) ≫ m₀
                                let ground : Ei ⟶ Spec (CommRingCat.of k) := pullback.snd y (p i)
                                let Jbase : X'.IdealSheafData := ∏ a ∈ s, (qE a).ker ^ weight a
                                let JH : G.obj.IdealSheafData := ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
                                let Jw : (Zb).IdealSheafData := ∏ a ∈ sV, ((mark a).ker.comap proj) ^ weightV a
                                let g : G.obj ⟶ Zb := G.toFirst ≫ c
                                let fY : G.obj ⟶ Y := g ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
                                let Dline : G.obj.Modules := (Scheme.Modules.pullback fY).obj D₀
                                let Vline : G.obj.Modules := (Scheme.Modules.pullback g).obj Jw.sheaf
                                let Ltrue : G.obj.Modules := TauCeti.SheafOfModules.tensorProduct G.obj.sheaf Dline
                                  (TauCeti.SheafOfModules.tensorProduct G.obj.sheaf JH.sheaf Vline)
                                let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
                                let PPlane : Scheme.{u} := Proj PP
                                let gB : Bsel ⟶ JG.subscheme := pullback.fst (bV ≫ fE) (Spec.map α)
                                let Hsel : Bsel.IdealSheafData := (JH.comap JG.subschemeι).comap gB
                                let Ksel : Esel.IdealSheafData := (Jbase.comap eV).comap eSel
                                let Lsel : Bsel.Modules := (Scheme.Modules.pullback gB).obj
                                  ((Scheme.Modules.pullback JG.subschemeι).obj Ltrue)
                                let rS : Esel ⟶ Spec (CommRingCat.of k) := pullback.snd fE (Spec.map α)
                                let rB : Bsel ⟶ Spec (CommRingCat.of k) := pullback.snd (bV ≫ fE) (Spec.map α)
                                let Ua : Z.Opens := y ⁻¹ᵁ ((BiranII.OriginalFirstPrebaseSurfaceZeroSection.originalFirstPrebaseSurfaceZeroSection π) ⁻¹ᵁ
                                  originalAbsoluteFirstCenterOffSupport (π := π) I)
                                let Ipre := (Ua.ι ≫ m₀).ker
                                let I_B : Bsel.IdealSheafData := Ipre.comap ((gB ≫ JG.subschemeι) ≫ g)
                                ∃ (bSel : Bsel ⟶ Esel) (lE : Vbase ⟶ Ei) (eP : Ei ≅ PPlane)
                                  (mZero : ∀ _a : Σ j, Marks j, Spec K ⟶ F)
                                  (mOwn : Marks i → (Spec K ⟶ Vbase))
                                  (mSel : Marks i → (Spec (CommRingCat.of k) ⟶ Esel)),
                                  IsPullback gB bSel bV eSel ∧
                                  BiranII.OriginalFirstPlaneCoordinateWitness.OriginalFirstPlaneCoordinates
                                    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                                    (hI := hI) (avoid := avoid) (owns := owns) i (coord i) (hKer i) eP ∧
                                  eP.hom ≫ Proj.toSpecCoeff (R := k) PP = ground ∧
                                  JG.subschemeι ≫ g = (bV ≫ lE) ≫ Eabs ∧
                                  IsIso ((eSel ≫ lE) ≫ eP.hom) ∧
                                  ((eSel ≫ lE) ≫ eP.hom) ≫ Proj.toSpecCoeff (R := k) PP = rS ∧
                                  (∀ a, IsPullback (mZero a) sZero fCut (qE a) ∧ mZero a ≫ fBase = 𝟙 (Spec K) ∧
                                    IsClosedImmersion (mZero a)) ∧
                                  (∀ a, mOwn a ≫ vE = mZero ⟨i,a⟩ ∧ mOwn a ≫ (vE ≫ fBase) = 𝟙 (Spec K) ∧
                                    IsClosedImmersion (mOwn a)) ∧
                                  (∀ a, IsPullback (mSel a) (Spec.map α) eSel (mOwn a) ∧
                                    mSel a ≫ rS = 𝟙 (Spec (CommRingCat.of k)) ∧ IsClosedImmersion (mSel a) ∧
                                    (mSel a).ker = (mOwn a).ker.comap eSel) ∧
                                  Ksel = (∏ a ∈ FOwn, (mSel a).ker ^ weight ⟨i,a⟩) ∧
                                  Pairwise (fun a b : Marks i => Disjoint (((mSel a).ker).support : Set ↥Esel)
                                    (((mSel b).ker).support : Set ↥Esel)) ∧

                                  let dmark : Marks i → Fin 2 → k := fun a => dir ⟨i,a⟩
                                  let coords : Marks i → k × k := fun a => (dmark a 0,dmark a 1)
                                  let w := (eSel ≫ lE) ≫ eP.hom
                                  (∀ a, mSel a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
                                    Spec.map (CommRingCat.ofHom (MvPolynomial.eval (EPIOneMarkedRees.markCoordinate (coords a)))) ≫ xZeroParameterization k) ∧
                                  finish
                                    (NativeAttachingJetDefectComparison k rB bSel w Hsel I_B Lsel FOwn coords
                                      (fun a => weight ⟨i,a⟩) (weightV i) ((eSel ≫ lE) ≫ Eabs = (eSel ≫ eV) ≫ c))
                                    (NativeCanonicalAttachingTopLayerComparison k rB bSel w I_B Lsel FOwn coords
                                      (fun a => weight ⟨i,a⟩) (weightV i)))

theorem actual_original_physical_selected_family_with_prescribed_top_layer
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (hY : IsProper π)
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    [hCoord : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))]
    (dir : (Σ i, Marks i) → Fin 2 → k)
    (hDir : ∀ i, Pairwise (fun a b : Marks i => dir ⟨i,a⟩ ≠ dir ⟨i,b⟩))
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (sV : Finset ι) (weightV : ι → ℕ) :
    SelectedFamily (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) And coord hKer dir s weight D₀ sV weightV := by
  classical
  obtain ⟨R,β,r,b,hTail⟩ :=
    actual_original_physical_selected_family_from_affine_marks
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hY coord hKer dir hDir
  let _ : Algebra k R := (β.hom.comp Polynomial.C).toAlgebra
  let t : R := β.hom Polynomial.X
  obtain ⟨h0,M,hProper,hEt,hRead,hEtCommon,hRegT,hβr,hr,hM,hAxes,e,he,hGoodD,δ,hED,hδ,hAff,hRest⟩ := hTail
  let E : (physicalSecondReesBase R).Opens := PrimeSpectrum.basicOpen δ
  let _ : IsAffine E.toScheme := hAff
  obtain ⟨V',hOwn,hForeign,hCover,hOverlap,hEach,hEtBase,hPointE,hGood,α,hα,hPoint,hOpen,hFlat,hAll⟩ :=
    hRest
  refine ⟨R,β,r,b,h0,M,hProper,hEt,hRead,hEtCommon,hRegT,hβr,hr,hM,hAxes,e,he,hGoodD,
    δ,hED,hδ,hAff,V',hOwn,hForeign,hCover,hOverlap,hEach,hEtBase,hPointE,hGood,α,hα,hPoint,hOpen,hFlat,?_⟩
  intro i Vbase eV JG bV Jcent
  obtain ⟨vE,hvE,hInt⟩ := hAll i
  refine ⟨vE,hvE,?_⟩
  intro fE Esel Bsel eSel Dsel
  refine ⟨hInt.1,hInt.2.1,hInt.2.2,?_⟩
  intro hi
  exact actual_original_selected_attaching_prescribed_top_layer
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper t r.hom M h0 E i hEtBase hPointE hGood
    s weight dir D₀ hD₀ sV weightV hi (coord i) (hKer i) (hCoord i) hr
    (fun a j => hAxes ⟨i,a⟩ j) V' hOwn hForeign
    (fun a n => (hEach ⟨i,a⟩).2.1 n) (fun a => (hEach a).2.2)
    (fun a => by
      obtain ⟨φ,_hCart,hJ,hC,_hEt,hF⟩ := (hEach a).1
      exact ⟨φ,hJ,hC,hF⟩)
    α hOpen hFlat vE hvE hα hPoint

end
end BiranII.OriginalPhysicalSelectedFamilyWithPrescribedTopLayer
