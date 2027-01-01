import BiranIINativeGroundAffineMarkedCoefficient
import BiranIIProjectiveCoordinateChartBasisFlexible
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Normalize a genuine arbitrary field-valued point of ordinary
polynomial Proj in one native standard chart. The same vector gives
literal field morphisms in every chart where its coordinate is
nonzero, with no new point or marking. -/
namespace EPI.ActualNativeProjectivePointNormalization
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open MvPolynomial TopologicalSpace
open BiranII.NativeGroundAffineMarkedCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} (k : Type (max u w)) [Field k]
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "H" b:arg => (Away G (MvPolynomial.X b))

private theorem coordinate_mem (b : σ) : (MvPolynomial.X b : MvPolynomial σ k) ∈ G 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k b)

/-- The literal standard affine chart of the fixed polynomial Proj. -/
def nativePointCoordinateChart (b : σ) : Spec (CommRingCat.of (H b)) ⟶ Proj G :=
  Proj.awayι G (MvPolynomial.X b) (coordinate_mem k b) Nat.one_pos

instance nativePointCoordinateChart_isOpenImmersion (b : σ) :
    IsOpenImmersion (nativePointCoordinateChart k b) := by
  unfold nativePointCoordinateChart
  infer_instance

private theorem normalized_coordinate_unit (a : σ → k) (b : σ) (hb : a b ≠ 0) :
    IsUnit (MvPolynomial.eval a (MvPolynomial.X b)) := by
  rw [MvPolynomial.eval_X]
  exact isUnit_iff_ne_zero.mpr hb

/-- Evaluation of the same homogeneous vector on an actual nonzero
standard chart is the homogeneous degree-zero localization lift. -/
def nativePointCoordinateLift (a : σ → k) (b : σ) (hb : a b ≠ 0) : H b →ₐ[k] k where
  toRingHom := Away.lift G (MvPolynomial.eval a) (normalized_coordinate_unit k a b hb)
  commutes' := by
    intro c
    rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
    change Away.lift G (MvPolynomial.eval a) (normalized_coordinate_unit k a b hb)
      (algebraMap (G 0) (H b) (algebraMap k (G 0) c)) = _
    rw [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap]
    exact MvPolynomial.eval_C (f := a) c

theorem native_point_coordinate_lift_ratio (a : σ → k) (b : σ) (hb : a b ≠ 0) (j : σ) :
    nativePointCoordinateLift k a b hb (TauCeti.MvPolynomial.awayXRatio (R := k) b j) =
      a j / a b := by
  change Away.lift G (MvPolynomial.eval a) (normalized_coordinate_unit k a b hb)
    (TauCeti.MvPolynomial.awayXRatio (R := k) b j) = _
  rw [TauCeti.MvPolynomial.awayXRatio_def, Away.lift_mk]
  simp only [pow_one, Units.val_inv_eq_inv_val, IsUnit.unit_spec, MvPolynomial.eval_X, div_eq_mul_inv]

theorem native_point_coordinate_chart_preimage (l b : σ) :
    (nativePointCoordinateChart k l) ⁻¹ᵁ Proj.basicOpen G (MvPolynomial.X b) =
      PrimeSpectrum.basicOpen (TauCeti.MvPolynomial.awayXRatio (R := k) l b) := by
  unfold nativePointCoordinateChart
  exact (Proj.awayι_preimage_basicOpen G (coordinate_mem k l) Nat.one_pos
    (coordinate_mem k b) Nat.one_pos).trans
      (congrArg PrimeSpectrum.basicOpen (TauCeti.MvPolynomial.isLocalizationElem_X (R := k) l b))

/-- Both actual field points lie over the same fixed homogeneous
vector, and equality is literal scheme morphism equality. -/
theorem native_point_coordinate_lift_same_projective_arrow
    (a : σ → k) (l b : σ) (hl : a l ≠ 0) (hb : a b ≠ 0) :
    Spec.map (CommRingCat.ofHom (nativePointCoordinateLift k a l hl).toRingHom) ≫
      nativePointCoordinateChart k l =
    Spec.map (CommRingCat.ofHom (nativePointCoordinateLift k a b hb).toRingHom) ≫
      nativePointCoordinateChart k b := by
  let φ := MvPolynomial.eval a
  let m : MvPolynomial σ k := MvPolynomial.X l * MvPolynomial.X b
  have hm : IsUnit (φ m) := by
    change IsUnit (φ (MvPolynomial.X l * MvPolynomial.X b))
    rw [map_mul]
    exact (normalized_coordinate_unit k a l hl).mul (normalized_coordinate_unit k a b hb)
  let ρ : Away G m →+* k := Away.lift G φ hm
  let L : H l →+* Away G m := awayMap G (coordinate_mem k b) (rfl : m = MvPolynomial.X l * MvPolynomial.X b)
  let R : H b →+* Away G m := awayMap G (coordinate_mem k l)
    (mul_comm (MvPolynomial.X l : MvPolynomial σ k) (MvPolynomial.X b) : m = MvPolynomial.X b * MvPolynomial.X l)
  have hL : ρ.comp L = (nativePointCoordinateLift k a l hl).toRingHom :=
    Away.lift_comp_awayMap φ (coordinate_mem k b) rfl hm (normalized_coordinate_unit k a l hl)
  have hR : ρ.comp R = (nativePointCoordinateLift k a b hb).toRingHom :=
    Away.lift_comp_awayMap φ (coordinate_mem k l)
      (mul_comm (MvPolynomial.X l : MvPolynomial σ k) (MvPolynomial.X b))
      hm (normalized_coordinate_unit k a b hb)
  have hLm : Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom L) =
      Spec.map (CommRingCat.ofHom (nativePointCoordinateLift k a l hl).toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hL]
  have hRm : Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom R) =
      Spec.map (CommRingCat.ofHom (nativePointCoordinateLift k a b hb).toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hR]
  have hA : Spec.map (CommRingCat.ofHom L) ≫ nativePointCoordinateChart k l =
      Spec.map (CommRingCat.ofHom R) ≫ nativePointCoordinateChart k b := by
    unfold nativePointCoordinateChart
    change Spec.map (CommRingCat.ofHom (awayMap G (coordinate_mem k b)
        (rfl : m = MvPolynomial.X l * MvPolynomial.X b))) ≫ _ =
      Spec.map (CommRingCat.ofHom (awayMap G (coordinate_mem k l)
        (mul_comm (MvPolynomial.X l : MvPolynomial σ k) (MvPolynomial.X b) :
          m = MvPolynomial.X b * MvPolynomial.X l))) ≫ _
    rw [Proj.SpecMap_awayMap_awayι G (coordinate_mem k l) Nat.one_pos
      (coordinate_mem k b) rfl,
      Proj.SpecMap_awayMap_awayι G (coordinate_mem k b) Nat.one_pos
      (coordinate_mem k l)
      (mul_comm (MvPolynomial.X l : MvPolynomial σ k) (MvPolynomial.X b))]
  rw [← hLm, ← hRm]
  simp only [Category.assoc, hA]

/-- Same actual rational mark, with a normalized homogeneous vector
whose nonzero entries exactly describe its original standard charts.
Every chart's field arrow is the actual localization lift, not just a
point-set equality. -/
theorem actual_native_projective_point_normalization
    (p : Spec (CommRingCat.of k) ⟶ Proj G)
    (hp : p ≫ Proj.toSpecCoeff G = 𝟙 (Spec (CommRingCat.of k))) :
    ∃ (l : σ) (a : σ → k), a l = 1 ∧
      (∀ b, p (⊥ : PrimeSpectrum k) ∈ Proj.basicOpen G (MvPolynomial.X b) ↔ a b ≠ 0) ∧
      ∀ b (hb : a b ≠ 0),
        Spec.map (CommRingCat.ofHom (nativePointCoordinateLift k a b hb).toRingHom) ≫
          nativePointCoordinateChart k b = p := by
  let _ : Subsingleton ↥(Spec (CommRingCat.of k)) := by
    change Subsingleton (PrimeSpectrum k)
    infer_instance
  let o : ↥(Spec (CommRingCat.of k)) := (⊥ : PrimeSpectrum k)
  have hcover : (⨆ b : σ, Proj.basicOpen G (MvPolynomial.X b)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X σ k).le
  obtain ⟨l,hl⟩ := Opens.mem_iSup.mp (hcover.ge (Opens.mem_top (p o)))
  let c := nativePointCoordinateChart k l
  have hRange : Set.range p ⊆ Set.range c := by
    rintro _ ⟨z,rfl⟩
    have hR : p o ∈ c.opensRange :=
      (Proj.opensRange_awayι G (MvPolynomial.X l) (coordinate_mem k l) Nat.one_pos).symm ▸ hl
    exact (Subsingleton.elim z o).symm ▸ hR
  let u : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (H l)) := IsOpenImmersion.lift c p hRange
  have hu : u ≫ c = p := IsOpenImmersion.lift_fac c p hRange
  have hc : c ≫ Proj.toSpecCoeff G = Spec.map (CommRingCat.ofHom (algebraMap k (H l))) :=
    Proj.awayι_toSpecCoeff G (coordinate_mem k l) Nat.one_pos
  have hGround : u ≫ Spec.map (CommRingCat.ofHom (algebraMap k (H l))) =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
    calc
      _ = (u ≫ c) ≫ Proj.toSpecCoeff G := by rw [Category.assoc,hc]
      _ = 𝟙 (Spec (CommRingCat.of k)) := by rw [hu,hp]
      _ = _ := (Spec.map_id _).symm
  obtain ⟨ψ,hψ⟩ := actual_native_ground_affine_point_algHom u hGround
  let a : σ → k := fun j => ψ (TauCeti.MvPolynomial.awayXRatio (R := k) l j)
  have ha : a l = 1 := by
    change ψ (TauCeti.MvPolynomial.awayXRatio (R := k) l l) = _
    rw [TauCeti.MvPolynomial.awayXRatio_self, map_one]
  have han : a l ≠ 0 := by rw [ha]; exact one_ne_zero
  have hψeq : ψ = nativePointCoordinateLift k a l han := by
    apply AlgHom.ext_of_adjoin_eq_top (TauCeti.MvPolynomial.adjoin_range_awayXRatio (R := k) l)
    rintro _ ⟨j,rfl⟩
    rw [native_point_coordinate_lift_ratio, ha, div_one]
  have hP : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ c = p :=
    (congrArg (· ≫ c) hψ).trans hu
  have hLift : Spec.map (CommRingCat.ofHom (nativePointCoordinateLift k a l han).toRingHom) ≫
      nativePointCoordinateChart k l = p := by
    change _ ≫ c = _
    rw [← hψeq,hP]
  refine ⟨l,a,ha,?_,?_⟩
  · intro b
    rw [← hP]
    change (Spec.map (CommRingCat.ofHom ψ.toRingHom) o) ∈
      c ⁻¹ᵁ Proj.basicOpen G (MvPolynomial.X b) ↔ _
    rw [show c ⁻¹ᵁ Proj.basicOpen G (MvPolynomial.X b) =
      PrimeSpectrum.basicOpen (TauCeti.MvPolynomial.awayXRatio (R := k) l b) from
        native_point_coordinate_chart_preimage k l b]
    change (PrimeSpectrum.comap ψ.toRingHom (⊥ : PrimeSpectrum k)) ∈
      PrimeSpectrum.basicOpen (TauCeti.MvPolynomial.awayXRatio (R := k) l b) ↔ a b ≠ 0
    rw [PrimeSpectrum.mem_basicOpen]
    change a b ∉ (⊥ : Ideal k) ↔ a b ≠ 0
    rw [Ideal.mem_bot]
  · intro b hb
    exact (native_point_coordinate_lift_same_projective_arrow k a l b han hb).symm.trans hLift

end
end EPI.ActualNativeProjectivePointNormalization
