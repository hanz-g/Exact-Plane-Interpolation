import BiranIIOriginalQuadraticCanonicalGenericMarkAI
import BiranIIOriginalPrincipalFormalBranchSameResidue

/-! The same native generic fibre Tη and the same marked arrows from the
original selected formal branch have algebraically independent actual
owner-chart coordinates over the coefficient field of the first-order
directions. No alternative rational marks are selected. -/
namespace BiranII.OriginalQuadraticChosenPrincipalNumericAI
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
open BiranII.OriginalQuadraticCanonicalGenericMarkAI BiranII.OriginalPrincipalFormalBranchSameResidue

theorem actual_original_quadratic_chosen_principal_numeric_ai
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
    (δ : R)
    (β : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of R)
    (hEt : Etale (Spec.map β))
    (hβr : β ≫ CommRingCat.ofHom r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
    (hδ : r δ ≠ 0)
    (hβ : β.hom Polynomial.X = t)
    (hβc : ∀ c : k, β.hom (Polynomial.C c) = algebraMap k R c)
    (hβMap : Spec.map β = mu t)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (dir : (Σ i, Marks i) × Fin 2 → k₀)
    (drift : (Σ i, Marks i) × Fin 2 → k)
    (hb : AlgebraicIndependent k₀ drift)
    (b : ∀ a : Σ i, Marks i, CommRingCat.of (A a.1) ⟶ CommRingCat.of R)
    (hM : ∀ a : Σ i, Marks i, (M a.1 a.2).graph = Polynomial.eval₂RingHom (b a).hom t)
    (hAxesRaw : ∀ (a : Σ i, Marks i) (j : Fin 2),
      (M a.1 a.2).graph (Polynomial.C (coord a.1 (MvPolynomial.X j))) =
        (M a.1 a.2).graph Polynomial.X *
          (algebraMap k R (algebraMap k₀ k (dir (a,j))) + t * algebraMap k R (drift (a,j)))) :
    let E : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen δ
    ∀ (K₀ : CommRingCat.{u}) (sZero : Spec K₀ ⟶ E.toScheme)
      (α : K₀ ⟶ CommRingCat.of k)
      (_hPoint : Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r)),
      ∃ (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
        (_hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe)),
        Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k)) ≫ l =
          Spec.map α ≫ sZero ∧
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
  intro E K₀ sZero α hPoint
  obtain ⟨_g,l,_hlg,_hg,_hgr,hResidue,hParameter⟩ :=
    actual_original_principal_formal_branch_same_selected_residue k (CommRingCat.of R)
      β (CommRingCat.ofHom r) hEt hβr δ hδ K₀ sZero α hPoint
  have hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe) :=
    (congrArg (fun u => (l ≫ E.ι) ≫ u) hβMap.symm).trans hParameter
  have hT (a : Σ i, Marks i) : (M a.1 a.2).graph Polynomial.X = t := by
    simp only [hM a,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
  have hAxes (a : Σ i, Marks i) (j : Fin 2) :
      (M a.1 a.2).graph (Polynomial.C (coord a.1 (MvPolynomial.X j))) =
        t * (algebraMap k R (algebraMap k₀ k (dir (a,j))) + t * algebraMap k R (drift (a,j))) := by
    simpa only [hT a] using hAxesRaw a j
  refine ⟨l,hl,hResidue,?_⟩
  exact actual_original_quadratic_canonical_generic_mark_ai
    (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns)
    t r M E l hl β hβ hβc hβMap coord dir drift hb hAxes

end
end BiranII.OriginalQuadraticChosenPrincipalNumericAI
