import BiranIIOriginalPrunedTauRelativeSameMarkedSection
import BiranIIOriginalGluedPrunedTauRelativeCartesianOpen
import BiranIIOriginalNativeRatioSelectedMarkedGraph
import BiranIIOriginalFirstPhysicalSigmaRoster
import BiranIINativeQuadraticRatioGraphTranslation

/-! The selected Cartesian graph of the actual registered mark in the same
native relative τ-chart. The open is furnished by the separated étale
selected graph, not postulated. -/
namespace BiranII.OriginalPhysicalSelectedQuadraticRatioGraphTranslatedEtale
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeQuadraticRatioGraphTranslation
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

/-- The actual selected open contains exactly the chosen graph as a pullback.
The marked lift maps to the same original registered roster entry. -/
theorem actual_original_physical_selected_quadratic_ratio_graph_translated_etale
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r) (mark : Σ i, Marks i) :
    let i : ι := mark.1
    let row : Entry i t r := M mark.1 mark.2
    let B₀ : CommRingCat.{u} := CommRingCat.of (Polynomial k)
    let R₀ : CommRingCat.{u} := CommRingCat.of R
    let Q₀ : CommRingCat.{u} := CommRingCat.of (RelativeRatios k)
    let Q₁ : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
    let f : Zb ⟶ Spec B₀ := originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    let g : Spec R₀ ⟶ Spec B₀ := originalGluedCommonParameter (k := k) t
    let b : Spec Q₁ ⟶ Spec Q₀ := Spec.map (CommRingCat.ofHom
      (MvPolynomial.map (σ := Fin 2) (Polynomial.eval₂RingHom (algebraMap k R) t)))
    ∀ (d : A i) (hτ : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
      (coord : AxisPolynomial k →ₐ[k] A i)
      (ha : ∀ j : Fin 2, Polynomial.C (coord (MvPolynomial.X j)) ∈ Jb i)
      [_hA : Algebra (AxisPolynomial k) (Localization.Away d)]
      (_hD : algebraMap (AxisPolynomial k) (Localization.Away d) =
        (algebraMap (A i) (Localization.Away d)).comp coord.toRingHom)
      (_hJloc : (Jb i).map (Polynomial.mapRingHom (algebraMap (A i) (Localization.Away d))) =
        BiranII.OriginalNativeTauTensorEquiv.nativePrunedTauLocalizedCentre (k := k) d)
      [_hCoord : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))]
      (_hu : IsUnit (row.graph (Polynomial.C d)))
      (dir drift : Fin 2 → k)
      (_hAxes : ∀ j : Fin 2, row.graph (Polynomial.C (coord (MvPolynomial.X j))) =
        row.graph Polynomial.X * (algebraMap k R (dir j) + t * algebraMap k R (drift j))),
      let N₀ : CommRingCat.{u} := CommRingCat.of (Nn i d)
      let a : Spec N₀ ⟶ Spec Q₀ := originalNativePrunedTauRatioArrow (Jb i) d coord ha
      let ell : pullback a b ⟶ pullback f g :=
        originalPrunedTauRelativeToGlued (π := π) (A := A) (v := v) (hv := hv)
          (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
          (i := i) (d := d) (hτ := hτ) (coord := coord) (ha := ha) (_hD := _hD) (t := t)
      let cR : Spec Q₁ ⟶ Spec R₀ :=
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))
      let γ : Spec R₀ ⟶ Spec Q₁ :=
        Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun j => algebraMap k R (dir j))))
      ∃ (U : (pullback a b).Opens) (sU : Spec R₀ ⟶ U.toScheme),
        IsOpenImmersion (U.ι ≫ ell) ∧
        IsPullback sU (𝟙 (Spec R₀)) ((U.ι ≫ pullback.snd a b) ≫ (nativeQuadraticRatioTranslation t (fun j => algebraMap k R (drift j))).hom) γ ∧
        sU ≫ (U.ι ≫ ell) = roster t r M mark ∧
        ((U.ι ≫ pullback.snd a b) ≫ (nativeQuadraticRatioTranslation t (fun j => algebraMap k R (drift j))).hom) ≫ cR = (U.ι ≫ ell) ≫ pullback.snd f g ∧
        Flat ((U.ι ≫ pullback.snd a b) ≫ (nativeQuadraticRatioTranslation t (fun j => algebraMap k R (drift j))).hom) ∧
          Etale ((U.ι ≫ pullback.snd a b) ≫ (nativeQuadraticRatioTranslation t (fun j => algebraMap k R (drift j))).hom) := by
  intro i row B₀ R₀ Q₀ Q₁ f g b d hτ coord ha hA hD hJloc hCoord hu dir drift hAxes N₀ a ell cR γ
  let e : pullback a b ⟶ Spec Q₁ := pullback.snd a b
  let slope : Fin 2 → R := fun j => algebraMap k R (dir j) + t * algebraMap k R (drift j)
  let _ : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)) := hCoord
  have hParam : row.graph.comp (Polynomial.mapRingHom (algebraMap k (A i))) =
      Polynomial.eval₂RingHom (algebraMap k R) t := by
    apply Polynomial.ringHom_ext
    · intro z
      change row.graph ((Polynomial.C z).map (algebraMap k (A i))) =
        Polynomial.eval₂ (algebraMap k R) t (Polynomial.C z)
      rw [Polynomial.map_C, Polynomial.eval₂_C]
      exact row.scalars z
    · change row.graph ((Polynomial.X : Polynomial k).map (algebraMap k (A i))) =
        Polynomial.eval₂ (algebraMap k R) t Polynomial.X
      rw [Polynomial.map_X, Polynomial.eval₂_X]
      exact row.parameter
  let s : Spec R₀ ⟶ pullback a b :=
    originalPrunedTauNativeRelativeMarkedLift (Jb i) row.graph row.centerImage
      row.regular d hu coord ha t slope hParam hAxes
  have hSame : s ≫ ell = roster t r M mark :=
    actual_original_pruned_tau_relative_same_marked_section (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      (i := i) (d := d) (hτ := hτ) (coord := coord) (ha := ha) (_hD := hD)
      (t := t) (m := row.graph) (hM := row.centerImage) (hReg := row.regular) (hu := hu)
      (q := slope) (hParam := hParam) (hAxes := hAxes)
  let _ : IsOpenImmersion ell :=
    (actual_original_pruned_tau_relative_cartesian_open (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      (i := i) (d := d) (hτ := hτ) (coord := coord) (ha := ha) (_hD := hD) (t := t)).2
  obtain ⟨U, sU, hU, hS, hEtaleU, hFlatU⟩ :=
    actual_original_native_ratio_selected_marked_graph (Jb i)
      row.graph row.centerImage row.regular d hu coord ha t slope hParam hAxes hJloc hτ hD
  have hU0 : sU ≫ U.ι = s := hU
  have hSameU : sU ≫ (U.ι ≫ ell) = roster t r M mark :=
    (Category.assoc sU U.ι ell).symm.trans
      ((congrArg (fun (j : Spec R₀ ⟶ pullback a b) => j ≫ ell) hU0).trans hSame)
  have hOver : ell ≫ pullback.snd f g = e ≫ cR :=
    (actual_original_pruned_tau_relative_projections (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i d hτ coord ha hD t).2
  have hOverU : (U.ι ≫ e) ≫ cR = (U.ι ≫ ell) ≫ pullback.snd f g :=
    (Category.assoc U.ι e cR).trans
      ((congrArg (fun (z : pullback a b ⟶ Spec R₀) => U.ι ≫ z) hOver.symm).trans
        (Category.assoc U.ι ell (pullback.snd f g)).symm)
  let _ : Etale (U.ι ≫ e) := hEtaleU
  let _ : Flat (U.ι ≫ e) := hFlatU
  obtain ⟨hTranslated,hBaseTranslated,hEtaleTranslated,hFlatTranslated⟩ :=
    actual_native_quadratic_ratio_graph_translate_target t
      (fun j => algebraMap k R (dir j)) (fun j => algebraMap k R (drift j))
      U.toScheme sU (U.ι ≫ e) hS ((U.ι ≫ ell) ≫ pullback.snd f g) hOverU
  exact ⟨U, sU, inferInstanceAs (IsOpenImmersion (U.ι ≫ ell)), hTranslated, hSameU,
    hBaseTranslated, hFlatTranslated, hEtaleTranslated⟩

end
end BiranII.OriginalPhysicalSelectedQuadraticRatioGraphTranslatedEtale
