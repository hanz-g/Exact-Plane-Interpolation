import EPIActualNativeProjectivePointNormalization
import EPIActualNativeProjectiveNormalizedPointIdeal
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The fixed homogeneous equations actually generate the ideal sheaf
of the SAME native projective mark on every coordinate chart. Outside
its actual support they generate the unit ideal. -/
namespace EPI.ActualNativeProjectivePointHomogeneousIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open EPI.ActualNativeProjectivePointNormalization EPI.ActualNativeProjectiveNormalizedPointIdeal
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} (k : Type (max u w)) [Field k]
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "H" b:arg => (Away G (MvPolynomial.X b))

theorem native_point_coordinate_lift_eq_normalized_field_read
    (a : σ → k) (b : σ) (hb : a b ≠ 0) :
    nativePointCoordinateLift k a b hb = nativeNormalizedPointChartFieldRead a b := by
  apply AlgHom.ext_of_adjoin_eq_top (TauCeti.MvPolynomial.adjoin_range_awayXRatio (R := k) b)
  rintro _ ⟨j,rfl⟩
  rw [native_point_coordinate_lift_ratio, native_normalized_point_chart_field_read_ratio a b hb j]

/-- The exact same rational point has one finite homogeneous generating
family, whose chart restrictions cut out its genuine ideal sheaf.
No comparison merely of zero sets. -/
theorem actual_native_projective_point_homogeneous_ideal
    (p : Spec (CommRingCat.of k) ⟶ Proj G)
    (hp : p ≫ Proj.toSpecCoeff G = 𝟙 (Spec (CommRingCat.of k))) :
    ∃ (l : σ) (a : σ → k), a l = 1 ∧
      ∀ b : σ,
        p.ker.comap (nativePointCoordinateChart k b) =
          Scheme.IdealSheafData.ofIdealTop
            ((Ideal.span (Set.range (nativePointLinearFormChart a l b))).map
              (Scheme.ΓSpecIso (CommRingCat.of (H b))).inv.hom) := by
  let _ : Subsingleton ↥(Spec (CommRingCat.of k)) := by
    change Subsingleton (PrimeSpectrum k)
    infer_instance
  let _ : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id (Proj.toSpecCoeff G) p hp
  obtain ⟨l,a,ha,hmem,hfactor⟩ := actual_native_projective_point_normalization k p hp
  refine ⟨l,a,ha,?_⟩
  intro b
  let c := nativePointCoordinateChart k b
  let J : Ideal (H b) := Ideal.span (Set.range (nativePointLinearFormChart a l b))
  change p.ker.comap c = Scheme.IdealSheafData.ofIdealTop
    (J.map (Scheme.ΓSpecIso (CommRingCat.of (H b))).inv.hom)
  by_cases hb : a b = 0
  · have hD : Disjoint (Set.range c) (Set.range p) := by
      apply Set.disjoint_left.mpr
      intro z hzC hzP
      obtain ⟨y,hy⟩ := hzP
      have hy' : y = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
      rw [hy'] at hy
      have hz : z ∈ c.opensRange := hzC
      have hB : z ∈ Proj.basicOpen G (MvPolynomial.X b) := by
        change z ∈ (Proj.awayι G (MvPolynomial.X b)
          (MvPolynomial.X_mem_homogeneousSubmodule b) Nat.one_pos).opensRange at hz
        rw [Proj.opensRange_awayι] at hz
        exact hz
      exact ((hmem b).mp (hy.symm ▸ hB)) hb
    let _ : IsEmpty ↥(pullback c p) := Scheme.isEmpty_pullback_iff.mpr hD
    have hTop : p.ker.comap c = ⊤ := by
      rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion p c]
      exact Scheme.ker_eq_top_of_isEmpty (pullback.fst c p)
    have hJ : J = ⊤ := native_normalized_point_chart_linear_ideal_of_zero a l b hb
    have hOfTop : (Scheme.IdealSheafData.ofIdealTop
        (⊤ : Ideal Γ(Spec (CommRingCat.of (H b)), ⊤))) = ⊤ := by
      apply Scheme.IdealSheafData.ext_of_isAffine
      simp
    rw [hTop,hJ,Ideal.map_top,hOfTop]
  · let f := nativePointCoordinateLift k a b hb
    let q : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (H b)) :=
      Spec.map (CommRingCat.ofHom f.toRingHom)
    have hq : q ≫ c = p := hfactor b hb
    have Hc : IsPullback q (𝟙 (Spec (CommRingCat.of k))) c p :=
      IsPullback.of_vert_isIso_mono ⟨hq.trans (Category.id_comp p).symm⟩
    have hK : p.ker.comap c = q.ker := by
      rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion p c,
        ← Hc.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
    have hJ : J = RingHom.ker f.toRingHom :=
      (native_normalized_point_chart_linear_ideal_eq_ker a l b ha hb).trans
        (congrArg (fun v : H b →ₐ[k] k => RingHom.ker v.toRingHom)
          (native_point_coordinate_lift_eq_normalized_field_read k a b hb).symm)
    rw [hK,hJ]
    change (Spec.map (CommRingCat.ofHom f.toRingHom)).ker = _
    exact Scheme.Hom.ker_Spec_map (CommRingCat.ofHom f.toRingHom)

end
end EPI.ActualNativeProjectivePointHomogeneousIdeal
