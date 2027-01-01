import BiranIIOriginalFirstPrebaseStrictSurfaceImage
import BiranIIFiniteIdealSheafOpenCover
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! Actual old marked centre on the original Y and its genuine own
affine/centre-free cover. The centre is exactly the finite original
marked roster, not another chosen subscheme. -/
namespace BiranII.OriginalFirstStrictMarkedCentreCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))



open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstCenterRelativeSourceDiagram



open BiranII.OriginalFirstPrebaseStrictSurfaceImage


open BiranII.FiniteIdealSheafOpenCover
open BiranII.OriginalSurfaceAffineLabel

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

private theorem original_closed_mark_unit_of_disjoint
    {X S V : Scheme.{u}} (m : S ⟶ X) [IsClosedImmersion m] [QuasiCompact m]
    (f : V ⟶ X) (hD : Disjoint (Set.range f) (Set.range m)) :
    m.ker.comap f = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  rw [Scheme.IdealSheafData.support_comap] at hx
  change f x ∈ (m.ker.support : Set ↥X) at hx
  rw [Scheme.Hom.support_ker m,m.isClosedEmbedding.isClosed_range.closure_eq] at hx
  exact (Set.disjoint_left.mp hD ⟨x,rfl⟩ hx).elim

private theorem original_open_marked_comap_iInf {X V : Scheme.{u}} {ν : Type w} [Finite ν]
    (f : V ⟶ X) [IsOpenImmersion f] (K : ν → X.IdealSheafData) :
    (⨅ a, K a).comap f = ⨅ a, (K a).comap f := by
  simpa only [top_inf_eq,Scheme.IdealSheafData.comap_top] using
    finite_idealSheaf_open_comap_inf f (⊤ : X.IdealSheafData) K

include hI avoid in
theorem actual_original_first_strict_marked_centre_cover :
    let J : Y.IdealSheafData := ⨅ a, (p a).ker
    let W : Y.Opens := sY ⁻¹ᵁ Wb
    let U : ι → Y.Opens := fun a => (v a).opensRange
    (∀ a, J.comap (v a) = Scheme.IdealSheafData.ofIdealTop
      ((RingHom.ker (AlgHom.toRingHom (ρi a))).map (Scheme.ΓSpecIso (CommRingCat.of (A a))).inv.hom)) ∧
    W = J.support.compl ∧ (W ⊔ (⨆ a, U a) = ⊤) ∧
    (∀ a b, a ≠ b → U a ⊓ U b ≤ W) := by
  classical
  intro J W U
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : ∀ a : ι, IsClosedImmersion (p a) := fun a =>
    isClosedImmersion_of_comp_eq_id π (p a) (hbase a)
  let _ : ∀ a : ι, QuasiCompact (p a) := fun a => by
    constructor
    intro V _ _
    exact (Set.toFinite ((p a) ⁻¹' V : Set (PrimeSpectrum k))).isCompact
  have hK (a : ι) : ((p a).ker.support : Set ↥Y) = Set.range (p a) := by
    rw [Scheme.Hom.support_ker,(p a).isClosedEmbedding.isClosed_range.closure_eq]
  have hJ (a : ι) : J.comap (v a) = Scheme.IdealSheafData.ofIdealTop
      ((RingHom.ker (AlgHom.toRingHom (ρi a))).map (Scheme.ΓSpecIso (CommRingCat.of (A a))).inv.hom) := by
    have hOther (b : ι) (hb : b ≠ a) : (p b).ker.comap (v a) = ⊤ :=
      original_closed_mark_unit_of_disjoint (p b) (v a) (avoid a b hb)
    change (⨅ b, (p b).ker).comap (v a) = _
    rw [original_open_marked_comap_iInf]
    have hInf : (⨅ b, (p b).ker.comap (v a)) = (p a).ker.comap (v a) := by
      apply le_antisymm (iInf_le _ a)
      apply le_iInf
      intro b
      by_cases hb : b = a
      · subst b
        exact le_rfl
      · rw [hOther b hb]
        exact le_top
    rw [hInf]
    let g := Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (ρi a)))
    have hg : g ≫ v a = p a :=
      original_surface_affine_point_reads_label (v := v a) (p := p a) (π := π)
        (hp := owns a) (hv := hv a) (hpk := hbase a)
    have H : IsPullback g (𝟙 (Spec (CommRingCat.of k))) (v a) (p a) :=
      IsPullback.of_vert_isIso_mono ⟨hg.trans (Category.id_comp _).symm⟩
    have hKerPB : (pullback.fst (v a) (p a)).ker = g.ker :=
      (Scheme.Hom.ker_comp_of_isIso H.isoPullback.hom (pullback.fst (v a) (p a))).symm.trans
        (congrArg (fun f : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (A a)) => f.ker)
          H.isoPullback_hom_fst)
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (p a) (v a), hKerPB]
    change (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (ρi a)))).ker = _
    simp only [Scheme.Hom.ker_Spec_map]
    rfl
  have hW : (W : Set ↥Y) = (⋃ a, Set.range (p a))ᶜ :=
    actual_original_first_prebase_zero_preimage_off_support π p hbase I hI
  have hUunit (a : ι) : (p a).ker.comap W.ι = ⊤ := by
    apply original_closed_mark_unit_of_disjoint
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨z,rfl⟩ := hx
    have hz : (W.ι z) ∈ (W : Set ↥Y) := z.property
    rw [hW] at hz
    exact hz (Set.mem_iUnion.mpr ⟨a,hy⟩)
  have hWunit : J.comap W.ι = ⊤ := by
    change (⨅ a, (p a).ker).comap W.ι = ⊤
    rw [original_open_marked_comap_iInf]
    simp only [hUunit,iInf_top]
  have hSupport : (J.support : Set ↥Y) = ⋃ a, Set.range (p a) := by
    ext x
    constructor
    · intro hx
      by_contra hm
      have hxW : x ∈ (W : Set ↥Y) := by rw [hW]; exact hm
      let z : W.toScheme := ⟨x,hxW⟩
      have hz : z ∈ ((J.comap W.ι).support : Set ↥(W.toScheme)) := by
        rw [Scheme.IdealSheafData.support_comap]
        exact hx
      rw [hWunit,Scheme.IdealSheafData.support_top] at hz
      exact hz
    · intro hx
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
      have hpa : x ∈ ((p a).ker.support : Set ↥Y) := by rw [hK a]; exact ha
      exact Scheme.IdealSheafData.support_antitone (show J ≤ (p a).ker from iInf_le _ a) hpa
  have hWC : W = J.support.compl := by
    apply TopologicalSpace.Opens.ext
    change (W : Set ↥Y) = (J.support : Set ↥Y)ᶜ
    rw [hW,hSupport]
  have hCover : W ⊔ (⨆ a, U a) = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ W
    · exact (show W ≤ W ⊔ (⨆ a, U a) from le_sup_left) hx
    · have hM : x ∈ ⋃ a, Set.range (p a) := by
        apply Classical.byContradiction
        intro hn
        apply hx
        change x ∈ (W : Set ↥Y)
        rw [hW]
        exact hn
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hM
      have hxU : x ∈ U a := owns a ha
      exact (show (⨆ a, U a) ≤ W ⊔ (⨆ a, U a) from le_sup_right)
        (TopologicalSpace.Opens.mem_iSup.mpr ⟨a,hxU⟩)
  have hSep (a b : ι) (hab : a ≠ b) : U a ⊓ U b ≤ W := by
    intro x hx
    change x ∈ (W : Set ↥Y)
    rw [hW]
    intro hxM
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hxM
    by_cases hca : c = a
    · subst c
      exact Set.disjoint_left.mp (avoid b a hab) hx.2 hc
    · exact Set.disjoint_left.mp (avoid a c hca) hx.1 hc
  exact ⟨hJ,hWC,hCover,hSep⟩

end
end BiranII.OriginalFirstStrictMarkedCentreCover
