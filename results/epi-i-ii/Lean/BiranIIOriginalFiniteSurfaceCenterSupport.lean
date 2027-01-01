import BiranIIOriginalFiniteSurfaceCenterOnOwnChart
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The support of the actual unweighted first center is the finite union of
the original zero-parameter labelled points on the original product. -/
namespace BiranII.OriginalFiniteSurfaceCenterSupport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ l, p l ≫ π = 𝟙 (Spec (CommRingCat.of k)))

theorem actual_original_zero_roster_mark_support (l : ι) :
    ((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker.support : Set ↥(pullback π (originalParameterProjection k))) = Set.range (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l) := by
  let t := originalParameterProjection k
  let m := originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l
  let z := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))
  let b := pullback.fst π t ≫ π
  have hm : m ≫ pullback.fst π t = p l :=
    pullback.lift_fst (p l) z ((hbase l).trans (original_zero_parameter_over_base k).symm)
  have hmb : m ≫ b = 𝟙 (Spec (CommRingCat.of k)) :=
    (Category.assoc m (pullback.fst π t) π).symm.trans
      ((congrArg (· ≫ π) hm).trans (hbase l))
  let _ : IsClosedImmersion m := isClosedImmersion_of_comp_eq_id b m hmb
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : QuasiCompact m := by
    constructor
    intro V _ _
    exact (Set.toFinite (m ⁻¹' V : Set (PrimeSpectrum k))).isCompact
  exact (Scheme.Hom.support_ker m).trans m.isClosedEmbedding.isClosed_range.closure_eq

theorem actual_original_finite_surface_center_support [Finite ι] [Nonempty ι]
    (I : (pullback π (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker) :
    (I.support : Set ↥(pullback π (originalParameterProjection k))) = ⋃ l, Set.range (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l) := by
  let X := pullback π (originalParameterProjection k)
  let m := originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase)
  let J : ι → X.IdealSheafData := fun l => (m l).ker
  have hIJ : I = iInf J := hI
  ext x
  change x ∈ I.support ↔ x ∈ ⋃ l, Set.range (m l)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let W : X.affineOpens := ⟨U, hU⟩
  have hxW : x ∈ W.val := hxU
  have hz : X.zeroLocus (U := W.val) (I.ideal W) =
      ⋃ l, X.zeroLocus (U := W.val) ((J l).ideal W) := by
    rw [hIJ, Scheme.IdealSheafData.ideal_iInf J, iInf_apply, Scheme.zeroLocus_iInf_of_nonempty]
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) hxW, hz]
  simp only [Set.mem_iUnion]
  refine exists_congr fun l => ?_
  have hmem : x ∈ ((J l).support : Set ↥X) ↔ x ∈ Set.range (m l) :=
    Iff.of_eq (congrArg (fun S : Set ↥X => x ∈ S)
      (actual_original_zero_roster_mark_support (π := π) (p := p) (hbase := hbase) l))
  exact (Scheme.IdealSheafData.mem_support_iff_of_mem (I := J l) hxW).symm.trans hmem

end
end BiranII.OriginalFiniteSurfaceCenterSupport
