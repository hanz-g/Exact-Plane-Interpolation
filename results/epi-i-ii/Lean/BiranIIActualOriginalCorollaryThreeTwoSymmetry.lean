import BiranIIActualOriginalOuterCornersHZero
import BiranIIActualOrderedCornerNoSplitTie
import BiranIIOriginalProjectiveBaseLineFinite

/-! Corollary 3.2, varying costs and block symmetry for all
nonnegative twists. On the SAME native original simultaneous
geometric family, the actual finite common restrictions give the
official outer corners. Use the actual attaching image codimensions
and the already checked ordering/zero omission, independently of
any critical/no-defect/H² assumptions or the negative beta gate. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.JointGluing BiranII.OriginalProjectiveBaseLineFinite
open BiranII.NativeSelectedMarkedDirectionCorner
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian BiranII.OriginalFirstPrebaseSurfaceZeroSection
open LinearMap Module
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
universe u w

theorem actual_original_corollary_three_two_symmetry
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {Marks : ι → Type u}
    [Finite (Σ i, Marks i)] [DecidableEq (Σ i, Marks i)]
    (p : ι → (Spec (.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (P₀ : ∀ i, Marks i → k × k) (hP₀ : ∀ i, Function.Injective (P₀ i))
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ)
    (nV : ι → ℕ) (D₀ : InvertibleSheaf Y)
    {τ : Type w} [DecidableEq τ] (block : ι → τ) :
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : ∀ i, Finite (Marks i) := fun i =>
      Finite.of_injective (fun mm => (⟨i,mm⟩ : Σ j, Marks j)) (by
        intro a b h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    let _ : ∀ i, Fintype (Marks i) := fun i => Fintype.ofFinite (Marks i)
    let FOwn : ∀ i, Finset (Marks i) := fun i => Finset.univ.filter
      (fun mm => (⟨i,mm⟩ : Σ j, Marks j) ∈ sH)
    let hWeight (i : ι) : Marks i → ℕ := fun mm => nH ⟨i,mm⟩
    let I : Y.IdealSheafData := ⨅ i, (p i).ker
    let β := I.blowupToBase
    let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let H (J : Finset ι) : ℤ :=
      Module.finrank k Γ(siteTensor ((Scheme.Modules.pullback β).obj D₀.obj)
        ((∏ i, (p i).ker ^ (nV i + if i ∈ J then 1 else 0)).comap β).sheaf,⊤)
    let c (i : ι) : ℤ := codim (range (selectedMovedTrace FOwn hWeight P₀ nV i))
    (∀ A B, blockCount block A = blockCount block B → H A = H B) →
      ∃ u : ℤ, maximumAt (corner H c) u ∧
      ∃ J : Finset ι, corner H c J = u ∧
        (∀ i ∈ J, c i ≠ 0) ∧
        (∀ i ∈ J, ∀ j, block i = block j → c i ≤ c j → j ∈ J) ∧
        ((∀ i j, block i = block j → c i = c j) → wholeBlocks block J) := by
  classical
  intro ovY finiteMarks fintypeMarks FOwn hWeight I β overX H c hh
  let _ : Y.Over (Spec (.of k)) := ovY
  let _ : ∀ i, Finite (Marks i) := finiteMarks
  let _ : ∀ i, Fintype (Marks i) := fintypeMarks
  let _ : I.blowup.Over (Spec (.of k)) := overX
  let _ : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper π)
  let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 2 π)
  have hFrames := EPI.ExtRow.Thickening.frames_line D₀
  have hFinite := actual_original_projective_base_line_cohomology_finite k π D₀.obj hFrames hProj
  have hH : H = outerOnY π p D₀.obj nV := funext fun J =>
    (actual_original_outer_all_corner_hZero π p hbase distinct D₀ nV hFinite.1 J).2
  have hGlue := original_surface_simultaneous_gluing π p hbase distinct P₀ hP₀ sH nH nV
    D₀.obj hFrames hFinite.1
  unfold simultaneousGluingResult at hGlue
  obtain ⟨u,hu,_hDef,hGeom,_⟩ := hGlue
  have hMax : maximumAt (corner H c) u := by
    rw [hH]
    exact hu
  refine ⟨u,hMax,?_⟩
  obtain ⟨A,alg,v,hv,hOpen,hp,coord,avoid,hEt,hKer,hLoc⟩ := hGeom
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  let I₁ : (Limits.pullback π (originalParameterProjection k)).IdealSheafData :=
    ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker
  let Zb := originalFirstGluedRees (π := π) (A := fun i => A i) (v := v) (hv := hv)
    (I := I₁) (p := p) (hbase := hbase) (hI := rfl) (avoid := avoid) (owns := hp)
  let proj := originalFirstGluedToProduct (π := π) (A := fun i => A i) (v := v) (hv := hv)
    (I := I₁) (p := p) (hbase := hbase) (hI := rfl) (avoid := avoid) (owns := hp)
  let Pu := originalGluedFirstToParameter (π := π) (A := fun i => A i) (v := v) (hv := hv)
    (I := I₁) (p := p) (hbase := hbase) (hI := rfl) (avoid := avoid) (owns := hp)
  let uY := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := fun i => A i) (v := v)
    (hv := hv) (I := I₁) (p := p) (hbase := hbase) (hI := rfl) (avoid := avoid) (owns := hp)
  let U : (Limits.pullback Pu (parameterZero (k := k))).Opens :=
    uY ⁻¹ᵁ ((originalFirstPrebaseSurfaceZeroSection π) ⁻¹ᵁ
      (originalAbsoluteFirstCenterOffSupport (π := π) I₁))
  let Jstr : Zb.IdealSheafData := (U.ι ≫ Limits.pullback.fst Pu (parameterZero (k := k))).ker
  let Jw : Zb.IdealSheafData := ∏ b ∈ (Finset.univ : Finset ι),
    (((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) b).ker).comap proj) ^ nV b
  let toY : Zb ⟶ Y := proj ≫ Limits.pullback.fst π (originalParameterProjection k)
  let Mpre : Jstr.subscheme.Modules := siteTensor
    ((Scheme.Modules.pullback (Jstr.subschemeι ≫ toY)).obj D₀.obj)
    ((Scheme.Modules.pullback Jstr.subschemeι).obj Jw.sheaf)
  let _ : Jstr.subscheme.Over (Spec (.of k)) := ⟨(Jstr.subschemeι ≫ toY) ≫ π⟩
  unfold fixedOuterMinimum at hLoc
  obtain ⟨r,eP,eR,eTrace,hGeom',hFinM,hCounts,_⟩ := hLoc
  let _ : Module.Finite k Γ(Mpre,⊤) := hFinM
  have hR := funext hCounts
  rw [hH,← hR] at hMax hh ⊢
  have hc : ∀ i, 0 ≤ c i := fun i => Int.natCast_nonneg _
  obtain ⟨J,hJ,hNZ,hOrder⟩ :=
    actual_corner_ordered_blocks_no_split_tie _ block c hc hh u hMax
  refine ⟨J,hJ,hNZ,hOrder,?_⟩
  intro hConst i hi j hij
  exact hOrder i hi j hij (hConst i j hij).le

end
end BiranII.JointOrdinary
