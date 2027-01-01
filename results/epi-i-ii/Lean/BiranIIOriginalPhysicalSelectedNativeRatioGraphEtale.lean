import BiranIIOriginalPhysicalSelectedNativeRatioGraph

/-! The selected Cartesian graph of the actual registered mark in the same
native relative τ-chart. The open is furnished by the separated étale
selected graph, not postulated. -/
namespace BiranII.OriginalPhysicalSelectedNativeRatioGraphEtale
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

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstGluedPhysicalTauChart
open BiranII.OriginalNativePrunedReesRestriction

local notation "chart" => (originalFirstGluedPhysicalTauChart (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

local notation "Hn" i:arg => (Ideal.affineBlowup (Jb i)
  (Polynomial.X : Polynomial (A i)) (Localization.Away (Polynomial.X : Polynomial (A i))))
local notation "Nn" i:arg d:arg => (Localization.Away
  (algebraMap (Polynomial (A i)) (Hn i) (Polynomial.C d)))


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
theorem actual_original_physical_selected_native_ratio_graph_etale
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
      (dir : Fin 2 → k)
      (_hAxes : ∀ j : Fin 2, row.graph (Polynomial.C (coord (MvPolynomial.X j))) =
        row.graph Polynomial.X * algebraMap k R (dir j)),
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
        IsPullback sU (𝟙 (Spec R₀)) (U.ι ≫ pullback.snd a b) γ ∧
        sU ≫ (U.ι ≫ ell) = roster t r M mark ∧
        (U.ι ≫ pullback.snd a b) ≫ cR = (U.ι ≫ ell) ≫ pullback.snd f g ∧
        Flat (U.ι ≫ pullback.snd a b) ∧ Etale (U.ι ≫ pullback.snd a b) := by
  intro i row B₀ R₀ Q₀ Q₁ f g b d hτ coord ha hA hD hJloc hCoord hu dir hAxes N₀ a ell cR γ
  let _ : Algebra (AxisPolynomial k) (Localization.Away d) := hA
  let _ : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)) := hCoord
  obtain ⟨U,sU,hOpen,hSquare,hSame,hOver,hFlat⟩ :=
    BiranII.OriginalPhysicalSelectedNativeRatioGraph.actual_original_physical_selected_native_ratio_graph
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M mark d hτ coord ha hD hJloc hu dir hAxes
  let C : CommRingCat.{u} := CommRingCat.of (AxisPolynomial k)
  let Z : CommRingCat.{u} := CommRingCat.of (Localization.Away d)
  let c : C ⟶ Z := @CommRingCat.ofHom (AxisPolynomial k) (Localization.Away d) _ _
    (algebraMap (AxisPolynomial k) (Localization.Away d))
  have hc : Etale (Spec.map c) := actual_original_localized_coordinate_etale d coord hD
  have hf : Flat (Spec.map c) := (Etale.iff_flat_and_formallyUnramified.mp hc).1
  have hf' : (algebraMap (AxisPolynomial k) (Localization.Away d)).Flat := Flat.SpecMap_iff.mp hf
  let _ : Module.Flat (AxisPolynomial k) (Localization.Away d) := RingHom.flat_algebraMap_iff.mp hf'
  let _ : Etale a := actual_original_native_pruned_tau_ratio_etale d coord (Jb i) hJloc hτ ha hD
  let _ : Etale (pullback.snd a b) := inferInstance
  exact ⟨U,sU,hOpen,hSquare,hSame,hOver,hFlat,inferInstance⟩

end
end BiranII.OriginalPhysicalSelectedNativeRatioGraphEtale
