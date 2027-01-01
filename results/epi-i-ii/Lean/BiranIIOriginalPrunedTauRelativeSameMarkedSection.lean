import BiranIIOriginalGluedPrunedTauRelativeProjections
import BiranIIOriginalPrunedTauNativeRelativeMarkedLift
import BiranIIOriginalNativePrunedMarkGluedComparison

namespace BiranII.OriginalPrunedTauRelativeSameMarkedSection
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

private theorem affineEvalSection {R : Type u} [CommRing R] (q : Fin 2 → R) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval q)) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)) =
        𝟙 (Spec (CommRingCat.of R)) := by
  let rr := CommRingCat.of R
  let pp := CommRingCat.of (MvPolynomial (Fin 2) R)
  let c : rr ⟶ pp := CommRingCat.ofHom MvPolynomial.C
  let m : pp ⟶ rr := CommRingCat.ofHom (MvPolynomial.eval q)
  have h : c ≫ m = 𝟙 rr :=
    CommRingCat.hom_ext (RingHom.ext (fun x => MvPolynomial.eval_C x))
  exact (Spec.map_comp c m).symm.trans
    ((congrArg Spec.map h).trans (Spec.map_id rr))

private theorem sameRelativeSectionOfProjections
    {N Q P X S B : Scheme.{u}}
    {a : N ⟶ Q} {b : P ⟶ Q} {f : X ⟶ B} {g : S ⟶ B}
    (j : N ⟶ X) (e : P ⟶ S) (m : S ⟶ N) (γ : S ⟶ P)
    (lf : S ⟶ X) (s : S ⟶ pullback a b)
    (ell : pullback a b ⟶ pullback f g) (old : S ⟶ pullback f g)
    (hs : (s ≫ pullback.fst a b = m) ∧ (s ≫ pullback.snd a b = γ))
    (hE : (ell ≫ pullback.fst f g = pullback.fst a b ≫ j) ∧
      (ell ≫ pullback.snd f g = pullback.snd a b ≫ e))
    (hO : (old ≫ pullback.fst f g = lf) ∧ (old ≫ pullback.snd f g = 𝟙 S))
    (hL : m ≫ j = lf) (hR : γ ≫ e = 𝟙 S) :
    s ≫ ell = old := by
  apply pullback.hom_ext
  · have h₁ : (s ≫ ell) ≫ pullback.fst f g =
        (s ≫ pullback.fst a b) ≫ j :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun (h : pullback a b ⟶ X) => s ≫ h) hE.1).trans
          (Category.assoc _ _ _).symm)
    exact h₁.trans ((congrArg (fun (h : S ⟶ N) => h ≫ j) hs.1).trans
      (hL.trans hO.1.symm))
  · have h₂ : (s ≫ ell) ≫ pullback.snd f g =
        (s ≫ pullback.snd a b) ≫ e :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun (h : pullback a b ⟶ S) => s ≫ h) hE.2).trans
          (Category.assoc _ _ _).symm)
    exact h₂.trans ((congrArg (fun (h : S ⟶ P) => h ≫ e) hs.2).trans
      (hR.trans hO.2.symm))

/-- Both original concrete scalar readbacks from the single whole-parameter identity. -/
theorem actual_native_mark_parameter_readbacks
    {Ai : Type u} [CommRing Ai] [Algebra k Ai]
    (m : Polynomial Ai →+* R) (t : R)
    (h : m.comp (Polynomial.mapRingHom (algebraMap k Ai)) =
      Polynomial.eval₂RingHom (algebraMap k R) t) :
    (m Polynomial.X = t) ∧
      ∀ r : k, m (Polynomial.C (algebraMap k Ai r)) = algebraMap k R r := by
  refine ⟨?_, ?_⟩
  · have hx := RingHom.congr_fun h (Polynomial.X : Polynomial k)
    change m ((Polynomial.X : Polynomial k).map (algebraMap k Ai)) =
      Polynomial.eval₂ (algebraMap k R) t Polynomial.X at hx
    simpa only [Polynomial.map_X, Polynomial.eval₂_X] using hx
  · intro r
    have hc := RingHom.congr_fun h (Polynomial.C r)
    change m ((Polynomial.C r).map (algebraMap k Ai)) =
      Polynomial.eval₂ (algebraMap k R) t (Polynomial.C r) at hc
    simpa only [Polynomial.map_C, Polynomial.eval₂_C] using hc

/-- The composed genuine native relative τ-mark is exactly the specified Rees section. -/
theorem actual_original_pruned_tau_relative_same_marked_section
    (i : ι) (d : A i) (hτ : (Polynomial.X : Polynomial (A i)) ∈ Jb i) :
    let N₀ : CommRingCat.{u} := CommRingCat.of (Nn i d)
    let B₀ : CommRingCat.{u} := CommRingCat.of (Polynomial k)
    let X₀ : Scheme.{u} := Zb
    let f : X₀ ⟶ Spec B₀ := originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    ∀ (coord : AxisPolynomial k →ₐ[k] A i)
      (ha : ∀ b : Fin 2, Polynomial.C (coord (MvPolynomial.X b)) ∈ Jb i)
      [_hA : Algebra (AxisPolynomial k) (Localization.Away d)]
      (_hD : algebraMap (AxisPolynomial k) (Localization.Away d) =
        (algebraMap (A i) (Localization.Away d)).comp coord.toRingHom)
      (t : R) (m : Polynomial (A i) →+* R)
      (hM : (Jb i).map m = Ideal.span ({m Polynomial.X} : Set R))
      (hReg : IsLeftRegular (m Polynomial.X)) (hu : IsUnit (m (Polynomial.C d)))
      (q : Fin 2 → R)
      (hParam : m.comp (Polynomial.mapRingHom (algebraMap k (A i))) =
        Polynomial.eval₂RingHom (algebraMap k R) t)
      (hAxes : ∀ b : Fin 2, m (Polynomial.C (coord (MvPolynomial.X b))) =
        m Polynomial.X * q b),
      let R₀ : CommRingCat.{u} := CommRingCat.of R
      let Q₀ : CommRingCat.{u} := CommRingCat.of (RelativeRatios k)
      let Q₁ : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
      let a : Spec N₀ ⟶ Spec Q₀ := originalNativePrunedTauRatioArrow (Jb i) d coord ha
      let b : Spec Q₁ ⟶ Spec Q₀ := Spec.map (CommRingCat.ofHom
        (MvPolynomial.map (σ := Fin 2) (Polynomial.eval₂RingHom (algebraMap k R) t)))
      let g : Spec R₀ ⟶ Spec B₀ := originalGluedCommonParameter (k := k) t
      let s : Spec R₀ ⟶ pullback a b :=
        originalPrunedTauNativeRelativeMarkedLift (Jb i) m hM hReg d hu
          coord ha t q hParam hAxes
      let ell : pullback a b ⟶ pullback f g :=
        originalPrunedTauRelativeToGlued (π := π) (A := A) (v := v) (hv := hv)
          (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
          (i := i) (d := d) (hτ := hτ) (coord := coord) (ha := ha) (_hD := _hD) (t := t)
      let old : Spec R₀ ⟶ pullback f g :=
        originalGluedRelativeGraphSection (π := π) (A := A) (v := v) (hv := hv)
          (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
          i m hτ hM hReg t (actual_native_mark_parameter_readbacks m t hParam).1
          (actual_native_mark_parameter_readbacks m t hParam).2
      s ≫ ell = old := by
  intro N₀ B₀ X₀ f coord ha hA hD t m hM hReg hu q hParam hAxes R₀ Q₀ Q₁ a b g s ell old
  let j : Spec N₀ ⟶ X₀ := originalGluedPrunedTauOpen (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    (i := i) (hτ := hτ) (d := d)
  let e : Spec Q₁ ⟶ Spec R₀ :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))
  let nm : Spec R₀ ⟶ Spec N₀ := Spec.map
    (CommRingCat.ofHom (nativePrunedMarkedLift (Jb i) m hM hReg d hu))
  let γ : Spec R₀ ⟶ Spec Q₁ := Spec.map (CommRingCat.ofHom (MvPolynomial.eval q))
  let lf : Spec R₀ ⟶ X₀ := originalFirstGluedGraphArrow (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    i m hτ hM hReg
  have hn : (s ≫ pullback.fst a b = nm) ∧ (s ≫ pullback.snd a b = γ) :=
    actual_original_pruned_tau_native_relative_marked_lift_projections (Jb i) m hM hReg d hu
      coord ha t q hParam hAxes
  have he : (ell ≫ pullback.fst f g = pullback.fst a b ≫ j) ∧
      (ell ≫ pullback.snd f g = pullback.snd a b ≫ e) :=
    actual_original_pruned_tau_relative_projections (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      (i := i) (d := d) (hτ := hτ) (coord := coord) (ha := ha) (_hD := hD) (t := t)
  have ho : (old ≫ pullback.fst f g = lf) ∧
      (old ≫ pullback.snd f g = 𝟙 (Spec R₀)) :=
    actual_original_relative_graph_projections (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i m hτ hM hReg t (actual_native_mark_parameter_readbacks m t hParam).1
        (actual_native_mark_parameter_readbacks m t hParam).2
  have hj : nm ≫ j = lf :=
    actual_original_native_pruned_mark_glued_graph_comparison
      (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i m hτ hM hReg d hu
  have hq : γ ≫ e = 𝟙 (Spec R₀) := affineEvalSection q
  exact sameRelativeSectionOfProjections j e nm γ lf s ell old hn he ho hj hq

end
end BiranII.OriginalPrunedTauRelativeSameMarkedSection
