import BiranIIOriginalQuadraticSelectedFormalGenericMarkCoordinates
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! The same native generic fibre Tη and the same marked arrows from the
original selected formal branch have algebraically independent actual
owner-chart coordinates over the coefficient field of the first-order
directions. No alternative rational marks are selected. -/
namespace BiranII.OriginalQuadraticCanonicalGenericMarkAI
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalFirstSelectedFormalGenericIso
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalSecondBaseChangedMarkSurfaceReadback BiranII.NativeGroundAffineMarkedCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w w'
variable {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k] {Y : Scheme.{u}}
local notation "L" => (FractionRing (PowerSeries k))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k L)))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L)))
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)

open BiranII.OriginalSelectedFormalGenericMarkedAffineReadback
open BiranII.OriginalFormalQuadraticArcGenericCoordinates
open BiranII.OriginalQuadraticSelectedFormalGenericMarkCoordinates

theorem actual_original_quadratic_canonical_generic_mark_ai
    (π : Y ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (I : (pullback π (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ i, (originalSurfaceZeroRosterMark
      (π := π) (p := p) (hbase := hbase) i).ker)
    (avoid : ∀ i j, j ≠ i → Disjoint (Set.range (v i)) (Set.range (p j)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    {R : Type u} [CommRing R] [Algebra k R] {Marks : ι → Type w'}
    (t : R) (r : R →+* k)
    (M : ∀ i, Marks i → (OriginalFirstPhysicalRosterEntry (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (owns := owns)) i t r)
    (E : (Spec (CommRingCat.of R)).Opens)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe))
    (β : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of R)
    (hβ : β.hom Polynomial.X = t)
    (hβc : ∀ c : k, β.hom (Polynomial.C c) = algebraMap k R c)
    (hβMap : Spec.map β = mu t)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (dir : (Σ i, Marks i) × Fin 2 → k₀)
    (drift : (Σ i, Marks i) × Fin 2 → k)
    (hb : AlgebraicIndependent k₀ drift)
    (hAxes : ∀ (a : Σ i, Marks i) (j : Fin 2),
      (M a.1 a.2).graph (Polynomial.C (coord a.1 (MvPolynomial.X j))) =
        t * (algebraMap k R (algebraMap k₀ k (dir (a,j))) + t * algebraMap k R (drift (a,j)))) :
    let Pu := originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    let pX := pullback.snd Pu (mu t)
    let pE := pullback.snd pX E.ι
    let gη := iL ≫ l
    let Tη := pullback pE gη
    let fη := pullback.fst pE gη
    let rT := pullback.snd pE gη
    let qE : (Σ i, Marks i) → (E.toScheme ⟶ pullback pX E.ι) :=
      originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v) (hv := hv)
        (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M E
    let pZ := (fη ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
    let toY : Tη ⟶ Y := pZ ≫ ((originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) ≫
      pullback.fst π (originalParameterProjection k))
    let marks : (Σ i, Marks i) → SplitEpi pE := fun a =>
      ⟨qE a,(actual_original_first_physical_sigma_open_mark_projections
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E a).2⟩
    let mη : (Σ i, Marks i) → (Spec (CommRingCat.of L) ⟶ Tη) := fun a =>
      ((marks a).pullback gη).section_
    IsPullback toY rT π gk ∧
      (∀ a, IsPullback (mη a) gη fη (qE a) ∧ mη a ≫ rT = 𝟙 _) ∧
      ∃ Q : ∀ a : Σ i, Marks i, A a.1 →ₐ[k] L,
        (∀ a, mη a ≫ toY = Spec.map (CommRingCat.ofHom (Q a).toRingHom) ≫ v a.1) ∧
        AlgebraicIndependent k₀ (fun b : (Σ i, Marks i) × Fin 2 =>
          Q b.1 (coord b.1.1 (MvPolynomial.X b.2))) ∧
        ∀ (Kη : Type u) [Field Kη] [Algebra L Kη] [Algebra k Kη] [IsScalarTower k L Kη]
          [Algebra k₀ Kη] [IsScalarTower k₀ L Kη],
          let aK := Spec.map (CommRingCat.ofHom (algebraMap L Kη))
          let TK := pullback rT aK
          let fK := pullback.fst rT aK
          let pTK := pullback.snd rT aK
          let marksη : (Σ i, Marks i) → SplitEpi rT := fun a => (marks a).pullback gη
          let mK : (Σ i, Marks i) → (Spec (CommRingCat.of Kη) ⟶ TK) :=
            fun a => ((marksη a).pullback aK).section_
          let QK : ∀ a : Σ i, Marks i, A a.1 →ₐ[k] Kη :=
            fun a => (IsScalarTower.toAlgHom k L Kη).comp (Q a)
          (∀ a, mK a ≫ pTK = 𝟙 _ ∧
            mK a ≫ fK ≫ toY = Spec.map (CommRingCat.ofHom (QK a).toRingHom) ≫ v a.1) ∧
          AlgebraicIndependent k₀ (fun b : (Σ i, Marks i) × Fin 2 =>
            QK b.1 (coord b.1.1 (MvPolynomial.X b.2))) := by
  classical
  intro Pu pX pE gη Tη fη rT qE pZ toY marks mη
  -- The parameter map is recovered from this EXACT original chosen l.
  let f : CommRingCat.of R ⟶ CommRingCat.of (PowerSeries k) := Spec.preimage (l ≫ E.ι)
  have hf : Spec.map f = l ≫ E.ι := Spec.map_preimage _
  have hβf : β ≫ f = CommRingCat.ofHom qe := by
    apply Spec.map_injective
    calc
      _ = Spec.map f ≫ Spec.map β := Spec.map_comp _ _
      _ = (l ≫ E.ι) ≫ Spec.map β := congrArg (· ≫ Spec.map β) hf
      _ = (l ≫ E.ι) ≫ mu t := congrArg ((l ≫ E.ι) ≫ ·) hβMap
      _ = _ := hl
  have hg : f.hom.comp β.hom = qe := by
    apply RingHom.ext
    intro z
    exact ConcreteCategory.congr_hom hβf z
  have hlg : l ≫ E.ι = Spec.map (CommRingCat.ofHom f.hom) := hf.symm
  obtain ⟨hPB,hRead⟩ := actual_original_quadratic_selected_formal_generic_mark_coordinates
    (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns)
    t r M E l hl β.hom f.hom hβ hβc hg hlg coord dir drift hb hAxes
  have hMark (a : Σ i, Marks i) : IsPullback (mη a) gη fη (qE a) :=
    (marks a).isPullback_pullback_section gη
  have hGround (a : Σ i, Marks i) : mη a ≫ rT = 𝟙 _ := ((marks a).pullback gη).id
  obtain ⟨Q,hQ,hAI⟩ := hRead mη hMark hGround
  refine ⟨hPB,fun a => ⟨hMark a,hGround a⟩,Q,hQ,hAI,?_⟩
  intro Kη _ _ _ _ _ _ aK TK fK pTK marksη mK QK
  refine ⟨?_,?_⟩
  · intro a
    refine ⟨((marksη a).pullback aK).id,?_⟩
    have hFirst : mK a ≫ fK = aK ≫ mη a :=
      (marksη a).pullback_section_fst aK
    calc
      _ = (mK a ≫ fK) ≫ toY := (Category.assoc _ _ _).symm
      _ = (aK ≫ mη a) ≫ toY := congrArg (fun u => u ≫ toY) hFirst
      _ = aK ≫ (mη a ≫ toY) := Category.assoc _ _ _
      _ = aK ≫ (Spec.map (CommRingCat.ofHom (Q a).toRingHom) ≫ v a.1) :=
        congrArg (fun u => aK ≫ u) (hQ a)
      _ = (aK ≫ Spec.map (CommRingCat.ofHom (Q a).toRingHom)) ≫ v a.1 :=
        (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun u => u ≫ v a.1)
        (Spec.map_comp (CommRingCat.ofHom (Q a).toRingHom)
          (CommRingCat.ofHom (algebraMap L Kη))).symm
  · let ψ : L →ₐ[k₀] Kη := IsScalarTower.toAlgHom k₀ L Kη
    have h := hAI.map' (f := ψ) ψ.injective
    change AlgebraicIndependent k₀
      (fun b : (Σ i, Marks i) × Fin 2 => algebraMap L Kη
        (Q b.1 (coord b.1.1 (MvPolynomial.X b.2))))
    exact h

end
end BiranII.OriginalQuadraticCanonicalGenericMarkAI
