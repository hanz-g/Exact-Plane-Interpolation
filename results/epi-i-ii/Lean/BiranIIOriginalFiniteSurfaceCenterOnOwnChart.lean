import BiranIIOriginalSurfaceAffineParameterMarkKernel
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Restrict the finite marked centre on the product to an affine chart of Y isolating the given
label. This concerns the centre itself, before taking ideal powers or blowing up. -/
namespace BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalSurfaceAffineParameterMarkKernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

private theorem open_comap_finite_iInf {X Y : Scheme.{u}} {ι : Type w} [Finite ι]
    (f : X ⟶ Y) [IsOpenImmersion f] (J : ι → Y.IdealSheafData) :
    (iInf J).comap f = ⨅ l, (J l).comap f := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (iInf J) f U,
    Scheme.IdealSheafData.ideal_iInf J, iInf_apply, Ideal.comap_iInf,
    Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  exact congrArg (fun F : ι → Ideal Γ(X, U) => iInf F)
    (funext fun l => (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (J l) f U).symm)

def originalSurfaceZeroRosterMark {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) {ι : Type w}
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ l, p l ≫ π = 𝟙 (Spec (CommRingCat.of k))) (l : ι) :
    Spec (CommRingCat.of k) ⟶ pullback π (originalParameterProjection k) :=
  pullback.lift (p l)
    (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k))))
    ((hbase l).trans (original_zero_parameter_over_base k).symm)

section Center
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y)
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable {ι : Type w} (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ l, p l ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (i : ι)

theorem actual_other_surface_zero_mark_unit_on_chart
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (l : ι) (hli : l ≠ i) :
    (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker.comap
      (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) = ⊤ := by
  let t := originalParameterProjection k
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let c := Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))
  let z := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))
  let m := (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l)
  have hj : j ≫ pullback.fst π t = c ≫ v :=
    (actual_surface_affine_parameter_cartesian (v := v) (π := π) (hv := hv)).w
  have hm : m ≫ pullback.fst π t = p l :=
    pullback.lift_fst (p l) z ((hbase l).trans (original_zero_parameter_over_base k).symm)
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let b := pullback.fst π t ≫ π
  have hmb : m ≫ b = 𝟙 (Spec (CommRingCat.of k)) :=
    (Category.assoc m (pullback.fst π t) π).symm.trans
      ((congrArg (· ≫ π) hm).trans (hbase l))
  let _ : IsClosedImmersion m := isClosedImmersion_of_comp_eq_id b m hmb
  let _ : QuasiCompact m := by
    constructor
    intro V _ _
    exact (Set.toFinite (m ⁻¹' V : Set (PrimeSpectrum k))).isCompact
  change m.ker.comap j = ⊤
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  have hx' : j x ∈ Set.range m := by
    rw [Scheme.IdealSheafData.support_comap] at hx
    change j x ∈ (m.ker.support : Set ↥(pullback π t)) at hx
    have hsupport : (m.ker.support : Set ↥(pullback π t)) = Set.range m :=
      (Scheme.Hom.support_ker m).trans m.isClosedEmbedding.isClosed_range.closure_eq
    exact (congrArg (fun S : Set ↥(pullback π t) => j x ∈ S) hsupport).mp hx
  obtain ⟨s, hs⟩ := hx'
  have hJ : pullback.fst π t (j x) = v (c x) := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun f : Spec (CommRingCat.of (Polynomial A)) ⟶ Y => f x) hj
  have hM : pullback.fst π t (m s) = p l s := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun f : Spec (CommRingCat.of k) ⟶ Y => f s) hm
  have hEq : p l s = v (c x) :=
    hM.symm.trans ((congrArg (fun q : ↥(pullback π t) => pullback.fst π t q) hs).trans hJ)
  exact False.elim (Set.disjoint_left.mp (avoid l hli) ⟨c x, rfl⟩ ⟨s, hEq⟩)

variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

theorem actual_original_finite_center_on_own_chart
    [IsOpenImmersion v] [Finite ι]
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker) :
    I.comap (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) =
      (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker.comap (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) := by
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let J : ι → (pullback π (originalParameterProjection k)).IdealSheafData :=
    fun l => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker
  let _ : IsOpenImmersion j :=
    actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  have hn (l : ι) (hl : l ≠ i) : (J l).comap j = ⊤ :=
    actual_other_surface_zero_mark_unit_on_chart
      (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (i := i) (avoid := avoid) l hl
  have hs : (⨅ l, (J l).comap j) = (J i).comap j := by
    apply le_antisymm
    · exact iInf_le _ i
    · apply le_iInf
      intro l
      by_cases hl : l = i
      · subst l
        exact le_rfl
      · rw [hn l hl]
        exact le_top
  change I.comap j = (J i).comap j
  exact (congrArg (fun L : (pullback π (originalParameterProjection k)).IdealSheafData =>
    L.comap j) hI).trans ((open_comap_finite_iInf j J).trans hs)

theorem actual_original_finite_center_on_own_chart_polynomial
    [IsOpenImmersion v] [Finite ι]
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    I.comap (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) =
      Scheme.IdealSheafData.ofIdealTop
        ((((RingHom.ker (originalSurfaceAffinePointCoeff
          (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i)).toRingHom).map
            Polynomial.C) ⊔ Ideal.span ({Polynomial.X} : Set (Polynomial A))).map
          (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv.hom) := by
  exact (actual_original_finite_center_on_own_chart
    (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (i := i) (avoid := avoid) (I := I) (hI := hI)).trans
      (actual_surface_affine_parameter_mark_kernel (v := v) (p := p i) (π := π)
        (hp := hp) (hv := hv) (hpk := hbase i))

end Center
end
end BiranII.OriginalFiniteSurfaceCenterOnOwnChart
