import EPIPaperIActualOriginalTenCenterTwoOpenBase
import EPIPaperIActualPlaneChartZeroSectionReadback
import BiranIIOriginalSurfaceAffineLabel

/-! A field-valued point in D₊(X₀) over the specified coefficient map factors canonically
through the affine chart. The coefficients are the pullbacks of Xᵢ/X₀. -/
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0MarkedPointNativeReadback

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open BiranII.OriginalSurfaceAffineLabel

universe u
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion

/-- The actual affine parameterization commutes with the coefficient map. -/
theorem originalParameterization_overCoefficients :
    parameterization K ≫ Proj.toSpecCoeff (grade K) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Poly₂ K))) := by
  let d := CommRingCat.ofHom (dehomogenize K)
  let b := CommRingCat.ofHom (algebraMap K (chartRing K))
  let e := CommRingCat.ofHom (algebraMap K (Poly₂ K))
  let i := Proj.awayι (grade K) (planeX₀ K) (planeX₀_degree K) Nat.zero_lt_one
  let q := Proj.toSpecCoeff (grade K)
  have hi : i ≫ q = Spec.map b :=
    Proj.awayι_toSpecCoeff (grade K) (planeX₀_degree K) Nat.zero_lt_one
  have hcoeff : b ≫ d = e := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change dehomogenize K (algebraMap K (chartRing K) c) = MvPolynomial.C c
    have h := congrArg (fun f : Poly₂ K →+* Poly₂ K => f (MvPolynomial.C c))
      (Reverse.dehomogenize_comp_toChart K)
    change dehomogenize K (Reverse.toChart K (MvPolynomial.C c)) = MvPolynomial.C c at h
    rw [Reverse.toChart_C] at h
    exact h
  change (Spec.map d ≫ i) ≫ q = Spec.map e
  exact (Category.assoc (Spec.map d) i q).trans
    ((congrArg (fun j : Spec (CommRingCat.of (chartRing K)) ⟶ Spec (CommRingCat.of K) =>
      Spec.map d ≫ j) hi).trans
    ((Spec.map_comp b d).symm.trans
      (congrArg (fun j : CommRingCat.of K ⟶ CommRingCat.of (Poly₂ K) => Spec.map j) hcoeff)))

private theorem originalMark_range_le
    (m : Spec (CommRingCat.of K) ⟶ originalPlane K)
    (hm : ⊤ ≤ m ⁻¹ᵁ originalOpen K) :
    Set.range m ⊆ Set.range (parameterization K) := by
  rintro z ⟨x, rfl⟩
  have hx : x ∈ m ⁻¹ᵁ originalOpen K := hm (show x ∈ (⊤ : (Spec (CommRingCat.of K)).Opens) from trivial)
  change m x ∈ originalOpen K at hx
  change m x ∈ (parameterization K).opensRange
  exact (congrArg (fun U : (originalPlane K).Opens => m x ∈ U)
    (originalX₀CoverParameterization_range (K := K))).mpr hx

/-- The actual coefficient algebra map is constructed from the open lift,
with the same base field and the same original structural arrow. -/
def originalMarkCoefficient
    (m : Spec (CommRingCat.of K) ⟶ originalPlane K)
    (hm : ⊤ ≤ m ⁻¹ᵁ originalOpen K)
    (hK : m ≫ Proj.toSpecCoeff (grade K) = 𝟙 (Spec (CommRingCat.of K))) :
    Poly₂ K →ₐ[K] K :=
  originalSurfaceAffinePointCoeff (v := parameterization K) (p := m)
    (hp := originalMark_range_le m hm) (π := Proj.toSpecCoeff (grade K))
    (hv := originalParameterization_overCoefficients) (hpk := hK)

theorem originalMarkCoefficient_factor
    (m : Spec (CommRingCat.of K) ⟶ originalPlane K)
    (hm : ⊤ ≤ m ⁻¹ᵁ originalOpen K)
    (hK : m ≫ Proj.toSpecCoeff (grade K) = 𝟙 (Spec (CommRingCat.of K))) :
    Spec.map (CommRingCat.ofHom (originalMarkCoefficient m hm hK).toRingHom) ≫
      parameterization K = m :=
  original_surface_affine_point_reads_label (v := parameterization K) (p := m)
    (hp := originalMark_range_le m hm) (π := Proj.toSpecCoeff (grade K))
    (hv := originalParameterization_overCoefficients) (hpk := hK)

private theorem appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (U : Y.Opens) (V : X.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

/-- The two values are read from the actual native degree-zero coordinate
sections, with the actual Γ(Spec K) coefficient isomorphism. -/
theorem originalMarkCoefficient_X_eq_actualPullback
    (m : Spec (CommRingCat.of K) ⟶ originalPlane K)
    (hm : ⊤ ≤ m ⁻¹ᵁ originalOpen K)
    (hK : m ≫ Proj.toSpecCoeff (grade K) = 𝟙 (Spec (CommRingCat.of K)))
    (j : Fin 2) :
    (originalMarkCoefficient m hm hK) (MvPolynomial.X j) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
        ((m.appLE (originalOpen K) ⊤ hm).hom
          ((Proj.awayToSection (grade K) (planeX₀ K)).hom (coordinateRatio K j))) := by
  let T := Spec (CommRingCat.of K)
  let A := affinePlane K
  let U := originalOpen K
  let v := parameterization K
  let φ := originalMarkCoefficient m hm hK
  let e : CommRingCat.of (Poly₂ K) ⟶ CommRingCat.of K := CommRingCat.ofHom φ.toRingHom
  let f : T ⟶ A := Spec.map e
  let s : Γ(originalPlane K, U) :=
    (Proj.awayToSection (grade K) (planeX₀ K)).hom (coordinateRatio K j)
  have hfm : f ≫ v = m := originalMarkCoefficient_factor m hm hK
  have hv : ⊤ ≤ v ⁻¹ᵁ U := top_le_preimage_originalOpen K
  have hf : ⊤ ≤ (f ≫ v) ⁻¹ᵁ U :=
    (congrArg (fun t : T ⟶ originalPlane K => ⊤ ≤ t ⁻¹ᵁ U) hfm).mpr hm
  have hTop : f.appLE ⊤ ⊤ le_top = f.appTop := f.appLE_eq_app
  have hcomp : (f ≫ v).appLE U ⊤ hf = v.appLE U ⊤ hv ≫ f.appTop := by
    rw [← hTop]
    exact (Scheme.Hom.appLE_comp_appLE f v U ⊤ ⊤ hv le_top).symm
  have hactual : m.appLE U ⊤ hm = v.appLE U ⊤ hv ≫ f.appTop :=
    (appLE_congr hfm U ⊤ hf hm).symm.trans hcomp
  have hvx : (v.appLE U ⊤ hv).hom s =
      (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom (MvPolynomial.X j) :=
    parameterization_appLE_coordinateRatio K j
  have hn : (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv ≫ f.appTop =
      e ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv :=
    (Scheme.ΓSpecIso_inv_naturality e).symm
  have hs : (m.appLE U ⊤ hm).hom s =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (φ (MvPolynomial.X j)) := by
    refine (congrArg (fun t : Γ(originalPlane K, U) ⟶ Γ(T, ⊤) => t.hom s) hactual).trans ?_
    change f.appTop.hom ((v.appLE U ⊤ hv).hom s) = _
    rw [hvx]
    exact congrArg (fun t : CommRingCat.of (Poly₂ K) ⟶ Γ(T, ⊤) =>
      t.hom (MvPolynomial.X j)) hn
  change φ (MvPolynomial.X j) = (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
    ((m.appLE U ⊤ hm).hom s)
  have hInv : (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (φ (MvPolynomial.X j))) =
        φ (MvPolynomial.X j) :=
    congrArg (fun t : CommRingCat.of K ⟶ CommRingCat.of K => t.hom (φ (MvPolynomial.X j)))
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id
  exact ((congrArg (fun a : Γ(T, ⊤) => (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom a) hs).trans
    hInv).symm

end
end EPIPaperI.OriginalX0MarkedPointNativeReadback
