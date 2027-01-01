import BiranIIOriginalSelectedFormalGenericMarkedAffineReadback
import BiranIIOriginalFormalQuadraticArcGenericCoordinates

/-! The same native generic fibre Tη and the same marked arrows from the
original selected formal branch have algebraically independent actual
owner-chart coordinates over the coefficient field of the first-order
directions. No alternative rational marks are selected. -/
namespace BiranII.OriginalQuadraticSelectedFormalGenericMarkCoordinates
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

theorem actual_original_quadratic_selected_formal_generic_mark_coordinates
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
    (β : Polynomial k →+* R) (g : R →+* PowerSeries k)
    (hβ : β Polynomial.X = t)
    (hβc : ∀ c : k, β (Polynomial.C c) = algebraMap k R c)
    (hg : g.comp β = qe)
    (hlg : l ≫ E.ι = Spec.map (CommRingCat.ofHom g))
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
    IsPullback toY rT π gk ∧
      ∀ (m : (Σ i, Marks i) → (Spec (CommRingCat.of L) ⟶ Tη)),
        (∀ a, IsPullback (m a) gη fη (qE a)) →
        (∀ a, m a ≫ rT = 𝟙 _) →
        ∃ Q : ∀ a : Σ i, Marks i, A a.1 →ₐ[k] L,
          (∀ a, m a ≫ toY = Spec.map (CommRingCat.ofHom (Q a).toRingHom) ≫ v a.1) ∧
          AlgebraicIndependent k₀ (fun b : (Σ i, Marks i) × Fin 2 =>
            Q b.1 (coord b.1.1 (MvPolynomial.X b.2))) := by
  classical
  intro Pu pX pE gη Tη fη rT qE pZ toY
  obtain ⟨hPull,hAt⟩ := actual_original_selected_formal_generic_marked_affine_readback
    (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns) t r M E l hl
  refine ⟨hPull,?_⟩
  intro m hMark hm
  choose Q hQ using fun a => hAt a (m a) (hMark a) (hm a)
  refine ⟨Q,hQ,?_⟩
  let x (b : (Σ i, Marks i) × Fin 2) : R :=
    (M b.1.1 b.1.2).graph (Polynomial.C (coord b.1.1 (MvPolynomial.X b.2)))
  have hx (b : (Σ i, Marks i) × Fin 2) :
      x b = β Polynomial.X *
        (β (Polynomial.C (algebraMap k₀ k (dir b))) + β Polynomial.X * β (Polynomial.C (drift b))) := by
    simpa only [x,hβ,hβc] using hAxes b.1 b.2
  have hAI := actual_original_formal_quadratic_arc_generic_coordinates_algebraicIndependent
    β g hg dir drift x hb hx
  have hReadAll (a : Σ i, Marks i) (z : A a.1) :
      Q a z = algebraMap (PowerSeries k) L (g ((M a.1 a.2).graph (Polynomial.C z))) := by
    let φ : A a.1 →+* R :=
      (M a.1 a.2).graph.comp (Polynomial.C : A a.1 →+* Polynomial (A a.1))
    let c : A a.1 →+* L := (algebraMap (PowerSeries k) L).comp (g.comp φ)
    have hArrow : gη ≫ E.ι ≫ Spec.map (CommRingCat.ofHom φ) =
        Spec.map (CommRingCat.ofHom c) := by
      calc
        _ = iL ≫ (l ≫ E.ι) ≫ Spec.map (CommRingCat.ofHom φ) := by
          simp only [gη,Category.assoc]
        _ = iL ≫ Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom φ) := by rw [hlg]
        _ = iL ≫ Spec.map (CommRingCat.ofHom (g.comp φ)) :=
          congrArg (fun a => iL ≫ a)
            (Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom g)).symm
        _ = _ := (Spec.map_comp (CommRingCat.ofHom (g.comp φ))
          (CommRingCat.ofHom (algebraMap (PowerSeries k) L))).symm
    have hNative := actual_original_second_base_changed_mark_surface_readback
      (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      t r M E gη a (m a) (hMark a)
    change m a ≫ toY =
      gη ≫ E.ι ≫ Spec.map (CommRingCat.ofHom φ) ≫ v a.1 at hNative
    have hNative' : m a ≫ toY =
        (gη ≫ E.ι ≫ Spec.map (CommRingCat.ofHom φ)) ≫ v a.1 := by
      simpa only [Category.assoc] using hNative
    have hNative'' : m a ≫ toY = Spec.map (CommRingCat.ofHom c) ≫ v a.1 :=
      hNative'.trans (congrArg (· ≫ v a.1) hArrow)
    have hSpec : Spec.map (CommRingCat.ofHom (Q a).toRingHom) =
        Spec.map (CommRingCat.ofHom c) :=
      (cancel_mono (v a.1)).mp ((hQ a).symm.trans hNative'')
    exact ConcreteCategory.congr_hom (Spec.map_injective hSpec) z
  have hCoord : (fun b : (Σ i, Marks i) × Fin 2 =>
        Q b.1 (coord b.1.1 (MvPolynomial.X b.2))) =
      (fun b => algebraMap (PowerSeries k) L (g (x b))) := by
    funext b
    exact hReadAll b.1 _
  rw [hCoord]
  exact hAI

end
end BiranII.OriginalQuadraticSelectedFormalGenericMarkCoordinates
