import BiranIIOriginalMovingDirectionProjectivePlaneFirstChart
import EPIPaperIOriginalLabelledPointDisjointness
import EPISchemeWeightedIdealProducts
import EPIPaperICriticalOriginalProjectivePlaneProper
import EPIActualNativeFrameTransport
import EPIActualSiteTensorPureSection
import BiranIINativeCofinalSiteTensorFrame
import BiranIINativeCofinalLineOfficialInvertible
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! The actual first global weighted line on the SAME official blowup
of the finite original affine-labelled roster. Distinctness is used
only for the product of the actual closed mark kernels and its
Cartier pullback. The coefficient readback is that of the original
plane parameterization, and the finite sections are those of this
literal twisted exceptional ideal, not a polynomial proxy. -/
namespace BiranII.OriginalMovingDirectionGlobalWeightedLine
open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.PowerTransport
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.NativeFromSpecBridge
open EPIPaperI.OriginalLabelledPointDisjointness
open EPI.SchemeWeightedIdealProducts
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.NativeCofinalSiteTensorFrame BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev originalFiniteProjectiveWeight (p : ι → k × k) (n : ι → ℕ) :
    (originalPlane k).IdealSheafData :=
  ∏ j, (originalPointX₀ (p j).1 (p j).2).ker ^ n j

abbrev originalFiniteProjectiveExceptionalWeight (p : ι → k × k) (n : ι → ℕ) :
    (originalFiniteProjectiveCenter p).blowup.IdealSheafData :=
  (originalFiniteProjectiveWeight p n).comap (originalFiniteProjectiveCenter p).blowupToBase

abbrev originalFiniteProjectiveWeightedLine (p : ι → k × k) (n : ι → ℕ) (d : ℤ) :
    (originalFiniteProjectiveCenter p).blowup.Modules :=
  siteTensor ((pullback (originalFiniteProjectiveCenter p).blowupToBase).obj
    (Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) d))
    (originalFiniteProjectiveExceptionalWeight p n).sheaf

private theorem actual_single_weight_map (a b : k) :
    ((originalPointX₀ a b).ker.ideal (nativeX₀AffineOpen k)).map
      (nativeX₀Coefficients k).toRingHom = markedIdeal (a,b) := by
  have h := original_weighted_center_map (fun _ : Fin 10 => a) (fun _ : Fin 10 => b)
    (fun _ : Fin 10 => 1)
  simpa only [pow_one,iInf_const,EPI.PolynomialJet.intersection] using h

theorem actual_original_finite_projective_weighted_ideal_affine_map
    (p : ι → k × k) (n : ι → ℕ) :
    ((originalFiniteProjectiveWeight p n).ideal (nativeX₀AffineOpen k)).map
        (nativeX₀Coefficients k).toRingHom =
      ∏ j, markedIdeal (p j) ^ n j := by
  let U := nativeX₀AffineOpen k
  let e := nativeX₀Coefficients k
  let J (j : ι) := (originalPointX₀ (p j).1 (p j).2).ker
  let ev : (originalPlane k).IdealSheafData →* Ideal Γ(originalPlane k, U.val) :=
    { toFun I := I.ideal U
      map_one' := by simp
      map_mul' _ _ := rfl }
  have h (j : ι) : (ev (J j ^ n j)).map e.toRingHom = markedIdeal (p j) ^ n j := by
    change ((J j ^ n j).ideal U).map e.toRingHom = _
    rw [Scheme.IdealSheafData.ideal_pow,Pi.pow_apply,Ideal.map_pow]
    exact congrArg (fun K : Ideal (Poly₂ k) => K ^ n j)
      (actual_single_weight_map (p j).1 (p j).2)
  change Ideal.mapHom e.toRingHom (ev (∏ j, J j ^ n j)) = _
  rw [map_prod,map_prod]
  exact Finset.prod_congr rfl (fun j _ => h j)

/-- Exact comap on the original coefficient chart for any given actual
chart map, in particular the same localized selected native pivot. -/
theorem actual_original_finite_projective_weighted_ideal_comap_coeff
    (p : ι → k × k) (n : ι → ℕ)
    {A : Type u} [CommRing A] (f : Poly₂ k →+* A) :
    (originalFiniteProjectiveWeight p n).comap
      (Spec.map (CommRingCat.ofHom f) ≫ parameterization k) =
      ofIdealTop (((∏ j, markedIdeal (p j) ^ n j).map f).map
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) := by
  let K := originalFiniteProjectiveWeight p n
  let U := nativeX₀AffineOpen k
  let hU : IsAffineOpen U.val := U.property
  let b := hU.fromSpec
  let r : Γ(originalPlane k, U.val) ⟶ CommRingCat.of (Poly₂ k) :=
    CommRingCat.ofHom (R:=Γ(originalPlane k, U.val)) (S:=Poly₂ k) (nativeX₀Coefficients k).toRingHom
  let a := Spec.map (CommRingCat.ofHom f)
  have hParam : Spec.map r ≫ b = parameterization k := nativeSpecCoordinate_fromSpec k
  have hRead : K.comap b = ofIdealTop ((K.ideal U).map
      (Scheme.ΓSpecIso Γ(originalPlane k, U.val)).inv.hom) :=
    Scheme.IdealSheafData.comap_fromSpec_eq_ofIdealTop K hU
  let J := K.ideal U
  let J₁ := J.map (nativeX₀Coefficients k).toRingHom
  calc
    K.comap (a ≫ parameterization k) = K.comap (a ≫ (Spec.map r ≫ b)) :=
      congrArg (fun v => K.comap (a ≫ v)) hParam.symm
    _ = ((K.comap b).comap (Spec.map r)).comap a :=
      (comap_comp K a (Spec.map r ≫ b)).trans
        (congrArg (fun L => L.comap a) (comap_comp K (Spec.map r) b))
    _ = ((ofIdealTop (J.map (Scheme.ΓSpecIso Γ(originalPlane k, U.val)).inv.hom)).comap
          (Spec.map r)).comap a :=
      congrArg (fun L => (L.comap (Spec.map r)).comap a) hRead
    _ = (ofIdealTop (J₁.map (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ k))).inv.hom)).comap a :=
      congrArg (fun L => L.comap a) (comap_ofIdealTop_map_ΓSpecIso_inv r J)
    _ = ofIdealTop ((J₁.map f).map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) :=
      comap_ofIdealTop_map_ΓSpecIso_inv (CommRingCat.ofHom f) J₁
    _ = _ := congrArg (fun L : Ideal (Poly₂ k) =>
      ofIdealTop ((L.map f).map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom))
      (actual_original_finite_projective_weighted_ideal_affine_map p n)

theorem actual_original_finite_projective_exceptional_weight_cartier
    (p : ι → k × k) (hd : Function.Injective p) (n : ι → ℕ) :
    (originalFiniteProjectiveExceptionalWeight p n).IsEffectiveCartier := by
  let I := originalFiniteProjectiveCenter p
  let β := I.blowupToBase
  let J (j : ι) := (originalPointX₀ (p j).1 (p j).2).ker
  have hDisj : Pairwise (fun a b => Disjoint (J a).support (J b).support) :=
    original_markKernel_pairwise_disjoint_support
      (fun j => (p j).1) (fun j => (p j).2) hd
  have hI : I = ∏ j, J j := by
    simpa only [I,originalFiniteProjectiveCenter,pow_one,J] using
      (prod_powers_eq_iInf_of_pairwise_disjoint_support J (fun _ => 1) hDisj).symm
  have hC : (I.comap β).IsEffectiveCartier := I.isEffectiveCartier_comap_blowupToBase
  have hProd : (∏ j, (J j).comap β).IsEffectiveCartier := by
    rw [← comap_prod,← hI]
    exact hC
  have hEach (j : ι) : ((J j).comap β).IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_prod_iff.mp hProd j (Finset.mem_univ j)
  change ((∏ j, J j ^ n j).comap β).IsEffectiveCartier
  rw [comap_prod]
  simp only [comap_pow]
  exact TauCeti.isEffectiveCartier_prod (fun j _ => TauCeti.isEffectiveCartier_pow (hEach j) _)

/-- The actual global section space used by the moving-direction rank
comparison is finite. No fixed bound on d or the first weights. -/
theorem actual_original_finite_projective_weighted_line_frames_and_finite
    (p : ι → k × k) (hd : Function.Injective p) (n : ι → ℕ) (d : ℤ) :
    let _ : (originalFiniteProjectiveCenter p).blowup.Over (Spec (CommRingCat.of k)) :=
      ⟨(originalFiniteProjectiveCenter p).blowupToBase ≫
        Proj.toSpecCoeff (R := k) (EPIPaperI.ActualPlaneChartZero.grade k)⟩
    HasNativeCofinalFrames (originalFiniteProjectiveWeightedLine p n d) ∧
      Module.Finite k Γ(originalFiniteProjectiveWeightedLine p n d,⊤) := by
  intro ov
  let I := originalFiniteProjectiveCenter p
  let X := I.blowup
  let P := originalPlane k
  let β := I.blowupToBase
  let π := Proj.toSpecCoeff (R := k) (EPIPaperI.ActualPlaneChartZero.grade k)
  let _ : X.Over (Spec (CommRingCat.of k)) := ov
  let G := EPIPaperI.ActualPlaneChartZero.grade k
  let D := Proj.twistingSheaf G d
  let H := originalFiniteProjectiveExceptionalWeight p n
  let L := originalFiniteProjectiveWeightedLine p n d
  have hCart : H.IsEffectiveCartier := actual_original_finite_projective_exceptional_weight_cartier p hd n
  have hH : HasNativeCofinalFrames H.sheaf := by
    apply ideal_hasNativeCofinalFrames H
    intro z
    obtain ⟨U,hU,a,ha,hId⟩ := hCart z
    exact ⟨U,hU,a,(Commute.isRegular_iff (fun r => mul_comm a r)).mpr ha,hId⟩
  let xs : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  have hx (a : Fin 3) : xs a ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule a
  have hCov : (⨆ a, Proj.basicOpen G (xs a)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G xs (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  have hD : HasNativeCofinalFrames D := proj_hasNativeCofinalFrames xs hx hCov d
  have hL : HasNativeCofinalFrames L :=
    actual_site_tensor_has_native_cofinal_frames _ _
      (pullback_hasNativeCofinalFrames β D hD) hH
  let _ : IsProper π := original_projective_plane_to_coefficient_isProper k
  let _ : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
  let _ : IsProper (X ↘ Spec (CommRingCat.of k)) := inferInstanceAs (IsProper (β ≫ π))
  let _ : L.IsFinitePresentation := (actual_native_cofinal_line_finitePresentation_and_quasicoherent L hL).1
  let _ : Module.Finite k (Cohomology L 0) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper k L 0
  exact ⟨hL,Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k X L)⟩

end
end BiranII.OriginalMovingDirectionGlobalWeightedLine
