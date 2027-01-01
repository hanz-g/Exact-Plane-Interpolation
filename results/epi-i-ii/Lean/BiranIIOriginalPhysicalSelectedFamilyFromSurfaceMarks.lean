import BiranIIOriginalPhysicalSelectedFamilyFromAffineMarks
import BiranIIOriginalSurfaceMarkedCoordinateRoster

/-! The actual original common selected family, now starting with the
manuscript's smooth proper surface, finite distinct original points and
distinct prescribed marked directions, rather than assumed affine charts.
The central center is the literal ideal intersection of the original
zero-parameter sections. -/
namespace BiranII.OriginalPhysicalSelectedFamilyFromSurfaceMarks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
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
open BiranII.OriginalPhysicalSelectedNativeRatioGraph
open BiranII.OriginalPhysicalSelectedRatioRosterBranches
open BiranII.OriginalFirstPhysicalSelectedPrincipalAffines
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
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
open BiranII.OriginalPhysicalCommonPrincipalEtaleVerticalSecondReesInput
open BiranII.OriginalSecondSelectedVerticalRosterIntegral
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalSecondRelativeGlueBase BiranII.SecondRelativeReesFixedDiagram
open BiranII.OriginalSecondRelativeReesPhysicalCharts BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalPhysicalSamePrincipalSelectedRoster BiranII.OriginalPreprunedUnitDenominator
open BiranII.OriginalPhysicalCommonGraphSetup BiranII.OriginalPhysicalSamePrincipalPreprunedRoster
open BiranII.OriginalFirstRelativeProperEtale
open BiranII.OriginalPhysicalSelectedFamilyFromAffineMarks BiranII.OriginalSurfaceMarkedCoordinateRoster
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w w'
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

theorem actual_original_physical_selected_family_from_surface_marks
    [Finite (Σ i, Marks i)]
    (hY : IsProper π)
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (dir : (Σ i, Marks i) → Fin 2 → k)
    (hDir : ∀ i, Pairwise (fun a b : Marks i => dir ⟨i,a⟩ ≠ dir ⟨i,b⟩)) :
    ∃ (A : ι → Type u) (rings : ∀ i, CommRing (A i)),
      let _ : ∀ i, CommRing (A i) := rings
      ∃ alg : ∀ i, Algebra k (A i),
        let _ : ∀ i, Algebra k (A i) := alg
        ∃ (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y)
          (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
          (hOpen : ∀ i, IsOpenImmersion (v i))
          (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i)),
          let _ : ∀ i, IsOpenImmersion (v i) := hOpen
          ∃ (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
            (avoid : ∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
            (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)))
            (_hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
              (v := v i) (p := p i) (hp := owns i) (π := π) (hv := hv i) (hpk := hbase i)).toRingHom =
              Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j))),
            let _ : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)) := hEtale
            let I : (pullback π (originalParameterProjection k)).IdealSheafData :=
              ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker
            let hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker := rfl
            let Pu := originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
            ∃ (R : CommRingCat.{u}) (β : CommRingCat.of (Polynomial k) ⟶ R) (r : R ⟶ CommRingCat.of k)
              (b : ∀ a : Σ i, Marks i, CommRingCat.of (A a.1) ⟶ R),
              let _ : Algebra k R := (β.hom.comp Polynomial.C).toAlgebra
              let t : R := β.hom Polynomial.X
              ∃ (h0 : Spec.map r ≫ (originalGluedCommonParameter (k := k) t) = parameterZero (k := k))
                (M : ∀ i, Marks i → (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (owns := owns)) i t r.hom),
                IsProper Pu ∧ Etale (Spec.map β) ∧ Spec.map β = (originalGluedCommonParameter (k := k) t) ∧ Etale ((originalGluedCommonParameter (k := k) t)) ∧
                  IsLeftRegular t ∧ β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)) ∧
                  (∀ z : k, r.hom (algebraMap k R z) = z) ∧
                  (∀ a : Σ i, Marks i, (M a.1 a.2).graph = Polynomial.eval₂RingHom (b a).hom t) ∧
                  (∀ (a : Σ i, Marks i) (j : Fin 2),
                    (M a.1 a.2).graph (Polynomial.C (coord a.1 (MvPolynomial.X j))) =
                      (M a.1 a.2).graph Polynomial.X * algebraMap k R (dir a j)) ∧
                ∃ e : Γ(Spec R,⊤),
                  let D : (physicalSecondReesBase R).Opens := (Spec R).basicOpen e
                  Spec.map r (⊥ : PrimeSpectrum k) ∈ D ∧ D ≤ (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) t r.hom M h0 ∧
                    let S : Scheme.{u} := physicalSecondReesBase R
                    let X₀ : Scheme.{u} := pullback Pu ((originalGluedCommonParameter (k := k) t))
                    let pX : X₀ ⟶ S := pullback.snd Pu ((originalGluedCommonParameter (k := k) t))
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
                            let J : X'.IdealSheafData := (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) t r.hom M E
                            let Off : X'.Opens := ⟨(J.support : Set ↥X')ᶜ, J.support.isClosed.isOpen_compl⟩
                            let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) t r.hom M E
                            let pE : X' ⟶ E.toScheme := pullback.snd pX inc
                            let JC : Ideal C := Ideal.span ({uE t} : Set C)
                            let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
                            let jC : C ⟶ K := ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K)
                              (Ideal.Quotient.mk JC)
                            let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
                            let q₀ := pullback.fst Pu ((originalGluedCommonParameter (k := k) t))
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
                              Etale (E.ι ≫ (originalGluedCommonParameter (k := k) t)) ∧
                              Spec.map (CommRingCat.ofHom r.hom) (⊥ : PrimeSpectrum k) ∈ E ∧
                              E ≤ (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) t r.hom M h0 ∧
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
                                    IsIntegral Esel ∧ (Dsel.support.compl : Set ↥Esel).Nonempty ∧ IsIntegral Bsel := by
  classical
  obtain ⟨A,alg,v,hv,hOpen,hp,coord,avoid,hEtale,hKer⟩ :=
    actual_original_surface_marked_pruned_coordinate_roster π p hbase distinct
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  let _ : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)) := hEtale
  let rings (i : ι) : CommRing (A i) := inferInstance
  refine ⟨fun i => ↥(A i),rings,alg,v,hv,hOpen,hp,coord,avoid,hEtale,hKer,?_⟩
  let I : (pullback π (originalParameterProjection k)).IdealSheafData :=
    ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker
  exact actual_original_physical_selected_family_from_affine_marks
    (π := π) (A := fun i => ↥(A i)) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := rfl) (avoid := avoid) (owns := hp) hY coord hKer dir hDir

end
end BiranII.OriginalPhysicalSelectedFamilyFromSurfaceMarks
