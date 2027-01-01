import BiranIIOriginalPhysicalSelectedQuadraticRatioGraphTranslatedEtale
import BiranIIOriginalFirstRelativePrunedTauVerticalLabel

/-! Make the pointwise genuine selected native branch into a collection over
the actual original Σ roster, without changing any index or marked arrow. -/
namespace BiranII.OriginalPhysicalSelectedQuadraticRatioRosterVerticalLabels
open BiranII.OriginalFirstRelativePrunedTauVerticalLabel
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalPointedCoordinateGraph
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

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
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

variable [Algebra k R]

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


local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)

theorem actual_selected_native_quadratic_ratio_translated_roster_keeps_vertical_labels
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (d : ∀ a : Σ i, Marks i, A a.1)
    (_ha : ∀ i (j : Fin 2), Polynomial.C (coord i (MvPolynomial.X j)) ∈ Jb i)
    [hAlg : ∀ a : Σ i, Marks i, Algebra (AxisPolynomial k) (Localization.Away (d a))]
    (_hD : ∀ a : Σ i, Marks i,
      algebraMap (AxisPolynomial k) (Localization.Away (d a)) =
        (algebraMap (A a.1) (Localization.Away (d a))).comp (coord a.1).toRingHom)
    (_hJloc : ∀ a : Σ i, Marks i,
      (Jb a.1).map (Polynomial.mapRingHom (algebraMap (A a.1) (Localization.Away (d a)))) =
        BiranII.OriginalNativeTauTensorEquiv.nativePrunedTauLocalizedCentre (k := k) (d a))
    [hCoord : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))]
    (_hu : ∀ a : Σ i, Marks i, IsUnit ((M a.1 a.2).graph (Polynomial.C (d a))))
    (dir drift : (Σ i, Marks i) → Fin 2 → k)
    (_hAxes : ∀ (a : Σ i, Marks i) (j : Fin 2),
      (M a.1 a.2).graph (Polynomial.C (coord a.1 (MvPolynomial.X j))) =
        (M a.1 a.2).graph Polynomial.X * (algebraMap k R (dir a j) + t * algebraMap k R (drift a j))) :
    let S : Scheme.{u} := Spec (CommRingCat.of R)
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let Q : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
    let cR : Spec Q ⟶ S := Spec.map
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))
    let γ (a : Σ i, Marks i) : S ⟶ Spec Q :=
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun j => algebraMap k R (dir a j))))
    let q := pullback.fst Pu (mu t)
    let m₀ := pullback.fst Pu (parameterZero (k := k))
    let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
    let Ei (i : ι) := pullback.fst y (p i) ≫ m₀
    ∃ (T : (Σ i, Marks i) → Scheme.{u})
      (j : ∀ a : Σ i, Marks i, T a ⟶ X₀)
      (sU : ∀ a : Σ i, Marks i, S ⟶ T a)
      (etaU : ∀ a : Σ i, Marks i, T a ⟶ Spec Q),
      (∀ a, IsOpenImmersion (j a)) ∧
      (∀ a, IsPullback (sU a) (𝟙 S) (etaU a) (γ a)) ∧
      (∀ a, sU a ≫ j a = roster t r M a) ∧
      (∀ a, etaU a ≫ cR = j a ≫ pX) ∧
      (∀ a, Flat (etaU a)) ∧ (∀ a, Etale (etaU a)) ∧
      ∀ a, m₀.ker.comap (j a ≫ q) = (Ei a.1).ker.comap (j a ≫ q) := by
  classical
  intro S X₀ pX Q cR γ q m₀ y Ei
  have hAt (a : Σ i, Marks i) :
      ∃ (T : Scheme.{u}) (j : T ⟶ X₀) (sU : S ⟶ T) (etaU : T ⟶ Spec Q),
        IsOpenImmersion j ∧ IsPullback sU (𝟙 S) etaU (γ a) ∧
          sU ≫ j = roster t r M a ∧ etaU ≫ cR = j ≫ pX ∧ Flat etaU ∧ Etale etaU ∧
            m₀.ker.comap (j ≫ q) = (Ei a.1).ker.comap (j ≫ q) := by
    let _ : Algebra (AxisPolynomial k) (Localization.Away (d a)) := hAlg a
    let _ : Etale (Spec.map (CommRingCat.ofHom (coord a.1).toRingHom)) := hCoord a.1
    have hx : (Polynomial.X : Polynomial (A a.1)) ∈ Jb a.1 :=
      actual_first_center_chart_tau_mem (v := v a.1) (π := π) (hv := hv a.1) (I := I)
        (p := p) (hbase := hbase) (i := a.1) (avoid := avoid a.1) (hI := hI) (hp := owns a.1)
    obtain ⟨U, sU, hOpen, hSquare, hSame, hOver, hFlat, hEta⟩ :=
      BiranII.OriginalPhysicalSelectedQuadraticRatioGraphTranslatedEtale.actual_original_physical_selected_quadratic_ratio_graph_translated_etale
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns)
        t r M a (d a) hx (coord a.1) (_ha a.1) (_hD a) (_hJloc a) (_hu a) (dir a) (drift a) (_hAxes a)
    have hRel := actual_original_relative_pruned_tau_zero_is_own_vertical_label
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) a.1 (d a) hx (coord a.1) (_ha a.1) (_hD a) t
    have hCut := congrArg (fun J' => Scheme.IdealSheafData.comap J' U.ι) hRel
    refine ⟨U.toScheme, _, sU, _, hOpen, hSquare, hSame, hOver, hFlat, hEta, ?_⟩
    simpa only [← Scheme.IdealSheafData.comap_comp, ← Category.assoc] using hCut
  choose T j sU etaU hOpen hSquare hSame hOver hFlat hEta hCut using hAt
  exact ⟨T, j, sU, etaU, hOpen, hSquare, hSame, hOver, hFlat, hEta, hCut⟩

end
end BiranII.OriginalPhysicalSelectedQuadraticRatioRosterVerticalLabels
