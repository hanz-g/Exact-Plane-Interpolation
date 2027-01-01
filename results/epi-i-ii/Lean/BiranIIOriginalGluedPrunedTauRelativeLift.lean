import BiranIIOriginalGluedPrunedTauRelativeRectangle

namespace BiranII.OriginalGluedPrunedTauRelativeLift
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

/-- The canonical arrow of the fixed rectangle, with no type reduction of the actual charts. -/
def liftPrunedRelativeRectangle {N Q P X S B : Scheme.{u}}
    (a : N ⟶ Q) (b : P ⟶ Q) (j : N ⟶ X) (e : P ⟶ S)
    (f : X ⟶ B) (g : S ⟶ B)
    (h : pullback.fst a b ≫ (j ≫ f) = (pullback.snd a b ≫ e) ≫ g) :
    pullback a b ⟶ pullback f g :=
  pullback.lift (pullback.fst a b ≫ j) (pullback.snd a b ≫ e)
    ((Category.assoc (pullback.fst a b) j f).trans h)

/-- The exact open native τ chart pulled back along the original whole parameter.
The ring and chart endpoints are elaborated in the order of the verified rectangle. -/
def originalPrunedTauRelativeToGlued
    (i : ι) (d : A i) (hτ : (Polynomial.X : Polynomial (A i)) ∈ Jb i) :
    let N₀ : CommRingCat.{u} := CommRingCat.of (Nn i d)
    let B₀ : CommRingCat.{u} := CommRingCat.of (Polynomial k)
    let X₀ : Scheme.{u} := Zb
    let _j : Spec N₀ ⟶ X₀ := originalGluedPrunedTauOpen (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      (i := i) (hτ := hτ) (d := d)
    let f : X₀ ⟶ Spec B₀ := originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    ∀ (coord : AxisPolynomial k →ₐ[k] A i)
      (ha : ∀ b : Fin 2, Polynomial.C (coord (MvPolynomial.X b)) ∈ Jb i)
      [_hA : Algebra (AxisPolynomial k) (Localization.Away d)]
      (_hD : algebraMap (AxisPolynomial k) (Localization.Away d) =
        (algebraMap (A i) (Localization.Away d)).comp coord.toRingHom) (t : R),
      let Q₀ : CommRingCat.{u} := CommRingCat.of (RelativeRatios k)
      let Q₁ : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
      let R₀ : CommRingCat.{u} := CommRingCat.of R
      let a : Spec N₀ ⟶ Spec Q₀ := originalNativePrunedTauRatioArrow (Jb i) d coord ha
      let b : Spec Q₁ ⟶ Spec Q₀ := Spec.map (CommRingCat.ofHom
        (MvPolynomial.map (σ := Fin 2) (Polynomial.eval₂RingHom (algebraMap k R) t)))
      let _e : Spec Q₁ ⟶ Spec R₀ := Spec.map
        (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))
      let g : Spec R₀ ⟶ Spec B₀ := originalGluedCommonParameter (k := k) t
      pullback a b ⟶ pullback f g := by
  intro N₀ B₀ X₀ j f coord ha hA hD t Q₀ Q₁ R₀ a b e g
  let w : Spec N₀ ⟶ Spec B₀ := originalGluedPrunedTauToParameter (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    (i := i) (hτ := hτ) (d := d)
  have H : IsPullback (pullback.fst a b) (pullback.snd a b ≫ e) w g :=
    actual_pruned_tau_relative_over_base_cartesian (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      (i := i) (d := d) (hτ := hτ) (coord := coord) (ha := ha) (_hD := hD) (t := t)
  have hw : w = j ≫ f := rfl
  have hc : pullback.fst a b ≫ (j ≫ f) = (pullback.snd a b ≫ e) ≫ g :=
    (congrArg (fun u : Spec N₀ ⟶ Spec B₀ => pullback.fst a b ≫ u) hw.symm).trans H.w
  exact liftPrunedRelativeRectangle a b j e f g hc

end
end BiranII.OriginalGluedPrunedTauRelativeLift
