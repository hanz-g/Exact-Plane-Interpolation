import BiranIIOriginalFirstSelectedFormalGenericIso
import BiranIIOriginalSecondBaseChangedMarkSurfaceReadback
import BiranIINativeGroundAffineMarkedCoefficient

/-! Read the precise formal generic Cartesian surface and the genuine
field-valued coordinate of every already given marked Cartesian section
on that same T and l. These are the original owner charts, not newly
selected rational points. The actual marked native kernel can therefore
be passed to the ordered configuration theorem. -/
namespace BiranII.OriginalSelectedFormalGenericMarkedAffineReadback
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
variable {k : Type u} [Field k] {Y : Scheme.{u}}
local notation "L" => (FractionRing (PowerSeries k))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k L)))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L)))
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)

theorem actual_original_selected_formal_generic_marked_affine_readback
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
    (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe)) :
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
      ∀ (a : Σ i, Marks i) (m : Spec (CommRingCat.of L) ⟶ Tη),
        IsPullback m gη fη (qE a) → m ≫ rT = 𝟙 _ →
        ∃ q : A a.1 →ₐ[k] L, m ≫ toY = Spec.map (CommRingCat.ofHom q.toRingHom) ≫ v a.1 := by
  intro Pu pX pE gη Tη fη rT qE pZ toY
  obtain ⟨e,hL,hY,_hPar⟩ := actual_original_first_selected_formal_generic_iso
    (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns) t E l hl
  have hPrY : e.hom ≫ pullback.fst π gk = toY := hY
  have hPrT : e.hom ≫ pullback.snd π gk = rT := hL
  have hComm : toY ≫ π = rT ≫ gk := by
    calc
      _ = (e.hom ≫ pullback.fst π gk) ≫ π := congrArg (· ≫ π) hPrY.symm
      _ = e.hom ≫ (pullback.fst π gk ≫ π) := Category.assoc _ _ _
      _ = e.hom ≫ (pullback.snd π gk ≫ gk) := congrArg (e.hom ≫ ·) pullback.condition
      _ = (e.hom ≫ pullback.snd π gk) ≫ gk := (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ gk) hPrT
  have H : IsPullback toY rT π gk := IsPullback.of_iso_pullback ⟨hComm⟩ e hPrY hPrT
  refine ⟨H,?_⟩
  intro a m hMark hm
  let u : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (A a.1)) :=
    gη ≫ E.ι ≫ Spec.map (CommRingCat.ofHom
      ((M a.1 a.2).graph.comp (Polynomial.C : A a.1 →+* Polynomial (A a.1))))
  have hRead := actual_original_second_base_changed_mark_surface_readback
    (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    t r M E gη a m hMark
  change m ≫ toY = gη ≫ E.ι ≫ Spec.map (CommRingCat.ofHom
    ((M a.1 a.2).graph.comp (Polynomial.C : A a.1 →+* Polynomial (A a.1)))) ≫ v a.1 at hRead
  have hU : m ≫ toY = u ≫ v a.1 := by
    simpa only [u,Category.assoc] using hRead
  exact actual_native_ground_affine_mark_factor π (v a.1) (hv a.1) rT toY H.w m hm u hU

end
end BiranII.OriginalSelectedFormalGenericMarkedAffineReadback
