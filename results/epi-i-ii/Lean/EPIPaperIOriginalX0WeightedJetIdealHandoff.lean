import EPIPaperIActualOriginalTenCenterX0PowerTransport
import EPIPaperIOriginalChartZeroAffineReesConsumer
import EPI.MarkedPush

/-! The actual plane's weighted intersection restricts to the already
formalized affine marked ideal. Transport the genuine global ideal identity
across the original over-plane square. The square still must be supplied. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0WeightedJetIdealHandoff

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.PowerTransport
open EPIPaperI.OriginalChartZeroAffineReesConsumer

universe u
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_weighted_base_comap_at_X₀ {K : Type u} [Field K]
    (a b : Fin 10 → K) (n : Fin 10 → ℕ) :
    (⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i).comap (parameterization K) =
      EPI.ChartExtension.baseIdeal (EPI.PolynomialJet.intersection n (fun i => (a i, b i))) := by
  let φ := parameterization K
  let _ : IsOpenImmersion φ := by
    change IsOpenImmersion (parameterization K)
    rw [parameterization_eq_inv_comp_ι K]
    infer_instance
  let O : (affinePlane K).affineOpens := ⟨⊤, isAffineOpen_top (affinePlane K)⟩
  let I : (originalPlane K).IdealSheafData := ⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i
  let P : Ideal (Poly₂ K) := EPI.PolynomialJet.intersection n (fun i => (a i, b i))
  let e := (φ.appIso (⊤ : (affinePlane K).Opens)).commRingCatIsoToRingEquiv
  let eS := (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).commRingCatIsoToRingEquiv
  have hRest : (I.comap φ).ideal O = (I.ideal (nativeX₀AffineOpen K)).map e.toRingHom :=
    (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I φ O).trans
      (Ideal.comap_symm (I := I.ideal (nativeX₀AffineOpen K)) e)
  have hMap : ((I.comap φ).ideal O).map eS.toRingHom = P :=
    (congrArg (Ideal.map eS.toRingHom) hRest).trans
      ((Ideal.map_map (I := I.ideal (nativeX₀AffineOpen K)) e.toRingHom eS.toRingHom).trans
        (original_weighted_center_map a b n))
  have hTop : (I.comap φ).ideal O = P.map eS.symm.toRingHom :=
    (Ideal.comap_map_of_bijective eS.toRingHom eS.bijective).symm.trans
      ((congrArg (Ideal.comap eS.toRingHom) hMap).trans
        (Ideal.comap_symm (I := P) eS.symm))
  change I.comap φ = Scheme.IdealSheafData.ofIdealTop (P.map eS.symm.toRingHom)
  exact (Scheme.IdealSheafData.equivOfIsAffine.symm_apply_apply (I.comap φ)).symm.trans
    (congrArg Scheme.IdealSheafData.ofIdealTop hTop)

/-- Whole ideal-sheaf equality on the actual full X₀ chart, not merely equality
of supports. The original whole ideal equality is precisely the output of Q. -/
theorem original_chart_weighted_jet_ideal_from_Q {K : Type u} [Field K]
    {Y : Scheme.{u}} (π : Y ⟶ originalPlane K)
    (a b : Fin 10 → K) (n : Fin 10 → ℕ)
    (e : (preimage₀ π).toScheme ≅ affineRees (fun i => (a i, b i)))
    (J : Y.IdealSheafData)
    (hπ : affineIntoOriginal π (fun i => (a i, b i)) e ≫ π =
      affineπ (fun i => (a i, b i)) ≫ parameterization K)
    (hJ : J = (⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i).comap π) :
    J.comap (affineIntoOriginal π (fun i => (a i, b i)) e) =
      EPI.MarkedCenter.sheaf n (fun i => (a i, b i)) := by
  let p : Fin 10 → K × K := fun i => (a i, b i)
  let I : (originalPlane K).IdealSheafData := ⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i
  let j := affineIntoOriginal π p e
  calc
    J.comap j = (I.comap π).comap j :=
      congrArg (fun A : Y.IdealSheafData => A.comap j) hJ
    _ = I.comap (j ≫ π) := (Scheme.IdealSheafData.comap_comp I j π).symm
    _ = I.comap (affineπ p ≫ parameterization K) :=
      congrArg (fun f : affineRees p ⟶ originalPlane K => I.comap f) hπ
    _ = (I.comap (parameterization K)).comap (affineπ p) :=
      Scheme.IdealSheafData.comap_comp I (affineπ p) (parameterization K)
    _ = (EPI.ChartExtension.baseIdeal (EPI.PolynomialJet.intersection n p)).comap (affineπ p) :=
      congrArg (fun A : (affinePlane K).IdealSheafData => A.comap (affineπ p))
        (original_weighted_base_comap_at_X₀ a b n)
    _ = EPI.MarkedCenter.sheaf n p :=
      (EPI.ChartExtension.weighted_spec (EPI.MarkedCenter.center p)
        (EPI.PolynomialJet.intersection n p)).symm

end
end EPIPaperI.OriginalX0WeightedJetIdealHandoff
