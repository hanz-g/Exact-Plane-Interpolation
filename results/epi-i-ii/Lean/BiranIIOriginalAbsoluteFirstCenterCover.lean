import BiranIIOriginalFirstCenterAffineRange
import BiranIIOriginalFiniteSurfaceCenterSupport

/-! On the actual original product, each selected affine range sees its own
zero-parameter mark and no other one. These ranges together with the actual
complement of the first center cover the product. Distinct ranges may meet,
but their intersections lie inside that complement. -/
namespace BiranII.OriginalAbsoluteFirstCenterCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterAffineRange BiranII.OriginalFiniteSurfaceCenterSupport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ l, p l ≫ π = 𝟙 (Spec (CommRingCat.of k)))

/-- The open complement of the support of the same original absolute center. -/
def originalAbsoluteFirstCenterOffSupport (I : (pullback π (originalParameterProjection k)).IdealSheafData) :
    (pullback π (originalParameterProjection k)).Opens :=
  ⟨(I.support : Set ↥(pullback π (originalParameterProjection k)))ᶜ, I.support.isClosed.isOpen_compl⟩

section Chart
variable {A : Type u} [CommRing A] [Algebra k A]
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))

theorem actual_first_range_contains_own_zero_mark
    (i : ι) (hp : Set.range (p i) ⊆ Set.range v) :
    Set.range (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i) ⊆ ((originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val : Set ↥(pullback π (originalParameterProjection k))) := by
  let X := pullback π (originalParameterProjection k)
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let _ : IsOpenImmersion j :=
    actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  let m := originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i
  let q := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
    (originalSurfaceAffinePointCoeff
      (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i)).toRingHom (0 : k)))
  have hq : q ≫ j = m :=
    actual_affine_zero_mark_is_original_product_mark
      (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i)
  have hU : (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val = j.opensRange :=
    actual_first_center_affine_range_is_opensRange (v := v) (π := π) (hv := hv)
  rintro x ⟨a, ha⟩
  change x ∈ (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val
  rw [hU]
  have hpa : j (q a) = m a := by
    simpa only [Scheme.Hom.comp_apply] using
      (congrArg (fun f : Spec (CommRingCat.of k) ⟶ X => f a) hq)
  exact ⟨q a, hpa.trans ha⟩

theorem actual_first_range_disjoint_other_zero_mark
    (i l : ι) (avoid : ∀ a, a ≠ i → Disjoint (Set.range v) (Set.range (p a))) (hne : l ≠ i) :
    Disjoint ((originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val : Set ↥(pullback π (originalParameterProjection k))) (Set.range (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l)) := by
  let X := pullback π (originalParameterProjection k)
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let _ : IsOpenImmersion j :=
    actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  let m := originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l
  have hU : (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val = j.opensRange :=
    actual_first_center_affine_range_is_opensRange (v := v) (π := π) (hv := hv)
  have hk : m.ker.comap j = ⊤ :=
    actual_other_surface_zero_mark_unit_on_chart
      (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (i := i) (avoid := avoid) l hne
  have hs : (m.ker.support : Set ↥X) = Set.range m :=
    actual_original_zero_roster_mark_support (π := π) (p := p) (hbase := hbase) l
  refine Set.disjoint_left.mpr ?_
  intro x hx hm
  change x ∈ (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val at hx
  rw [hU] at hx
  change x ∈ Set.range j at hx
  obtain ⟨a, rfl⟩ := hx
  have hm' : j a ∈ m.ker.support :=
    (congrArg (fun S : Set ↥X => j a ∈ S) hs).mpr hm
  have ha : a ∈ (m.ker.comap j).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hm'
  rw [hk, Scheme.IdealSheafData.support_top] at ha
  change a ∈ (∅ : Set ↥(Spec (CommRingCat.of (Polynomial A)))) at ha
  exact ha
end Chart

section Roster
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

theorem actual_absolute_first_center_cover
    [Finite ι] [Nonempty ι] (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i)) :
    originalAbsoluteFirstCenterOffSupport (π := π) I ⊔ (⨆ i, (originalFirstCenterAffineRange (v := v i) (π := π) (hv := hv i)).val) = ⊤ := by
  let X := pullback π (originalParameterProjection k)
  have hs : (I.support : Set ↥X) = ⋃ l, Set.range (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l) :=
    actual_original_finite_surface_center_support (π := π) (p := p) (hbase := hbase) I hI
  refine top_le_iff.mp ?_
  intro x _
  apply TopologicalSpace.Opens.mem_sup.mpr
  by_cases hx : x ∈ (I.support : Set ↥X)
  · right
    have hu : x ∈ ⋃ l, Set.range (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l) :=
      (congrArg (fun S : Set ↥X => x ∈ S) hs).mp hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨i, actual_first_range_contains_own_zero_mark (v := v i) (π := π) (hv := hv i)
        (p := p) (hbase := hbase) i (owns i) hi⟩
  · left
    exact hx

theorem actual_distinct_first_center_ranges_meet_off_support
    [Finite ι] [Nonempty ι] (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
    (i j : ι) (hij : i ≠ j) :
    (originalFirstCenterAffineRange (v := v i) (π := π) (hv := hv i)).val ⊓ (originalFirstCenterAffineRange (v := v j) (π := π) (hv := hv j)).val ≤ originalAbsoluteFirstCenterOffSupport (π := π) I := by
  let X := pullback π (originalParameterProjection k)
  have hs : (I.support : Set ↥X) = ⋃ l, Set.range (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l) :=
    actual_original_finite_surface_center_support (π := π) (p := p) (hbase := hbase) I hI
  intro x hx
  have hxy := TopologicalSpace.Opens.mem_inf.mp hx
  change x ∉ (I.support : Set ↥X)
  intro hix
  have hu : x ∈ ⋃ l, Set.range (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l) :=
    (congrArg (fun S : Set ↥X => x ∈ S) hs).mp hix
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hu
  by_cases hli : l = i
  · subst l
    exact (Set.disjoint_left.mp (actual_first_range_disjoint_other_zero_mark
      (v := v j) (π := π) (hv := hv j) (p := p) (hbase := hbase) j i (avoid j) hij)) hxy.2 hl
  · exact (Set.disjoint_left.mp (actual_first_range_disjoint_other_zero_mark
      (v := v i) (π := π) (hv := hv i) (p := p) (hbase := hbase) i l (avoid i) hli)) hxy.1 hl

end Roster
end
end BiranII.OriginalAbsoluteFirstCenterCover
