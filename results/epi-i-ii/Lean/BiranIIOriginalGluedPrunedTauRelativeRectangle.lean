import BiranIIOriginalGluedPrunedTauParameter
import BiranIIOriginalRatioPlaneBaseChange

/-! Base rectangle for the same glued native pruned τ chart. The original
parameter leg is fixed before introducing the unrelated ratio-side algebra. -/
namespace BiranII.OriginalGluedPrunedTauRelativeRectangle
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

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))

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

theorem actual_pruned_tau_relative_over_base_cartesian
    (i : ι) (d : A i) (hτ : (Polynomial.X : Polynomial (A i)) ∈ Jb i) :
    let jParam := originalGluedPrunedTauToParameter (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (i := i) (hτ := hτ) (d := d)
    ∀ (coord : AxisPolynomial k →ₐ[k] A i)
      (ha : ∀ b : Fin 2, Polynomial.C (coord (MvPolynomial.X b)) ∈ Jb i)
      [_hA : Algebra (AxisPolynomial k) (Localization.Away d)]
      (_hD : algebraMap (AxisPolynomial k) (Localization.Away d) =
        (algebraMap (A i) (Localization.Away d)).comp coord.toRingHom) (t : R),
      let N₀ : CommRingCat.{u} := CommRingCat.of (Nn i d)
      let P₀ : CommRingCat.{u} := CommRingCat.of (Polynomial k)
      let Q₀ : CommRingCat.{u} := CommRingCat.of (RelativeRatios k)
      let Q₁ : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
      let R₀ : CommRingCat.{u} := CommRingCat.of R
      let a : Spec N₀ ⟶ Spec Q₀ := originalNativePrunedTauRatioArrow (Jb i) d coord ha
      let b : Spec Q₁ ⟶ Spec Q₀ := Spec.map (CommRingCat.ofHom
        (MvPolynomial.map (σ := Fin 2) (Polynomial.eval₂RingHom (algebraMap k R) t)))
      let e : Spec Q₁ ⟶ Spec R₀ := Spec.map
        (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))
      let g : Spec R₀ ⟶ Spec P₀ := originalGluedCommonParameter (k := k) t
      IsPullback (pullback.fst a b) (pullback.snd a b ≫ e) jParam g := by
  intro jParam coord ha hA hD t N₀ P₀ Q₀ Q₁ R₀ a b e g
  let c : Spec Q₀ ⟶ Spec P₀ := Spec.map
    (CommRingCat.ofHom (MvPolynomial.C : Polynomial k →+* RelativeRatios k))
  have hLeft : jParam = a ≫ c :=
    actual_original_glued_pruned_tau_parameter (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      (i := i) (d := d) (hτ := hτ) (coord := coord) (ha := ha) (_hD := hD)
  have H₀ : IsPullback (pullback.fst a b) (pullback.snd a b) a b := IsPullback.of_hasPullback a b
  have H₁ : IsPullback b e c g :=
    actual_original_ratio_plane_coefficient_cartesian (Polynomial.eval₂RingHom (algebraMap k R) t)
  exact Eq.mp (congrArg (fun x : Spec N₀ ⟶ Spec P₀ =>
    IsPullback (pullback.fst a b) (pullback.snd a b ≫ e) x g) hLeft.symm) (H₀.paste_vert H₁)

end
end BiranII.OriginalGluedPrunedTauRelativeRectangle
