import EPINativeActualOldCenterSignedRestrictionDegree
import EPIPaperISeamLabelling
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! The old restriction of the literal relative fast ideal has degree
22 on the same original center. The old-line-and-exceptional product
has exactly the original 22 distinct rational cut points. Together
with eleven copies of the actual center conormal (degree 4), this
determines the degree of the actual relative fast ideal on every
bridge over this center. No new curve or numerical class of the
relative fast ideal is assumed. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.FirstNormalNativeLine
open EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.SectionCurve (Oplus total strictClass)
open EPI.Incidence.Coble.Hartogs
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open MvPolynomial
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}
open Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open EPI.Incidence.Coble.RelativeCurve (fastIdeal)
open EPI.Incidence.Coble.ModifiedCentre (product_branches)
open EPI.Incidence.Coble.OldNodes (fast_cut factor)
open EPI.Incidence.Coble.FiberEquation (special_fast remaining oldLine center)

theorem actual_original_fast_ideal_center_degree
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    let _ : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
    ((InvertibleSheaf.pullback ((FiberEquation.center V).subschemeι ≫ t)).obj
      a.family.surface.1.isEffectiveCartier.toInvertibleSheaf).eulerDegree K = 22 := by
  classical
  intro overZ
  let Z := (FiberEquation.center V).subscheme
  let : Z.Over (Spec (.of K)) := overZ
  let : IsIntegral Z := IntegralFiber.integral_center a
  let : ConnectedSpace Z := inferInstance
  let : IsProper (Z ↘ Spec (.of K)) := SmoothFiber.center_proper V
  let : SmoothOfRelativeDimension 1 (Z ↘ Spec (.of K)) := SmoothFiber.center_smooth a
  let : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial Z).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K (InvertibleSheaf.trivial Z).obj 0
  let : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial Z).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper K (InvertibleSheaf.trivial Z).obj 1
  let C := FiberEquation.center V
  let Q := oldLine e * remaining e
  let I := fastIdeal V W
  let hI := a.family.surface.1.isEffectiveCartier
  let hC := alpha_actual_center_effectiveCartier a h
  have hOrder : oldLine e * center V ^ 11 * remaining e = Q * C ^ 11 := by
    change oldLine e * center V ^ 11 * remaining e =
      (oldLine e * remaining e) * center V ^ 11
    ac_rfl
  have hFactor : I.comap t = Q * C ^ 11 :=
    (special_fast h a.family.toGlobal).trans hOrder
  have hQpow : (Q * C ^ 11).IsEffectiveCartier := hOrder ▸ a.central.fast
  let hQ := hQpow.of_mul_left
  let hIC : (I.comap t).IsEffectiveCartier := hFactor.symm ▸ hQpow
  let hPow := TauCeti.isEffectiveCartier_pow hC 11
  let p := OldNodes.fast V h.apart
  have hp := OldNodes.fast_cut V h.apart
  have hTrace : Q.comap C.subschemeι = ∏ α : Marked.Label, (p α).ker := by
    change (oldLine e * remaining e).comap (center V).subschemeι = _
    rw [← product_branches, comap_prod]
    exact hp.product
  let _ : IsProper (SmoothFiber.centerMap V) := SmoothFiber.center_proper V
  let _ : SmoothOfRelativeDimension 1 (SmoothFiber.centerMap V) := SmoothFiber.center_smooth a
  have hPt (α : Marked.Label) : (p α).ker.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (s:=p α) (f:=SmoothFiber.centerMap V) (hs:=hp.ground α)).isEffectiveCartier
  have hPtDeg (α : Marked.Label) : (hPt α).toInvertibleSheaf.eulerDegree K = (-1 : ℤ) := by
    let : IsClosedImmersion (p α) := hp.closed α
    let : IsIso ((p α).ker.subschemeι ≫ Z ↘ Spec (.of K)) :=
      Scheme.Hom.isIso_ker_subschemeι_comp (p α) (hp.ground α)
    exact (hPt α).eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso K (p α).ker
  have hAll : (∏ α : Marked.Label, (p α).ker).IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_prod (fun α _ ↦ hPt α)
  let hTraceC : (Q.comap C.subschemeι).IsEffectiveCartier := hTrace.symm ▸ hAll
  let c (α : Marked.Label) := mk (hPt α).toInvertibleSheaf
  have hTraceClass : mk hTraceC.toInvertibleSheaf = ∏ α : Marked.Label, c α := by
    refine (mk_toInvertibleSheaf_congr hTraceC hAll hTrace).trans ?_
    have hp := mk_toInvertibleSheaf_prod (Finset.univ : Finset Marked.Label) (fun α _ ↦ hPt α)
    exact hp.trans (Finset.prod_attach Finset.univ c)
  have hSum (s : Finset Marked.Label) :
      LineBundleClass.eulerDegree K (∏ α ∈ s, c α) = -(s.card : ℤ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert α s hn ih =>
      have ha : LineBundleClass.eulerDegree K (c α) = -1 := hPtDeg α
      rw [Finset.prod_insert hn, eulerDegree_mul_of_smooth, ha, ih, Finset.card_insert_of_notMem hn]
      omega
  have hQdeg : LineBundleClass.eulerDegree K (mk hTraceC.toInvertibleSheaf) = (-22 : ℤ) := by
    rw [hTraceClass, hSum]
    norm_num [Marked.Label]
  have hProdClass : LineBundleClass.pullback t (mk hI.toInvertibleSheaf) =
      mk hQ.toInvertibleSheaf * (mk hC.toInvertibleSheaf) ^ 11 :=
    (hI.pullback_mk_toInvertibleSheaf (g:=t) hIC).trans
      ((mk_toInvertibleSheaf_congr hIC (TauCeti.isEffectiveCartier_mul hQ hPow) hFactor).trans
        ((mk_toInvertibleSheaf_mul hQ hPow).trans
          (congrArg (mk hQ.toInvertibleSheaf * ·) (mk_toInvertibleSheaf_pow hC 11))))
  have hPullClass : LineBundleClass.pullback (C.subschemeι ≫ t) (mk hI.toInvertibleSheaf) =
      mk hTraceC.toInvertibleSheaf *
        (LineBundleClass.pullback C.subschemeι (mk hC.toInvertibleSheaf)) ^ 11 := by
    rw [← LineBundleClass.pullback_comp, hProdClass, LineBundleClass.pullback_mul,
      LineBundleClass.pullback_pow, hQ.pullback_mk_toInvertibleSheaf (g:=C.subschemeι) hTraceC]
  let M := LineBundleClass.pullback C.subschemeι (mk hC.toInvertibleSheaf)
  have hM : LineBundleClass.eulerDegree K M = 4 := by
    change LineBundleClass.eulerDegree K (LineBundleClass.pullback C.subschemeι
      (mk hC.toInvertibleSheaf)) = 4
    rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
    exact actual_original_old_center_conormal_degree a h
  have hMD (n : ℕ) : LineBundleClass.eulerDegree K (M ^ n) = (n : ℤ) * 4 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, eulerDegree_mul_of_smooth, ih, hM]
      omega
  change ((InvertibleSheaf.pullback (C.subschemeι ≫ t)).obj hI.toInvertibleSheaf).eulerDegree K = 22
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk, hPullClass,
    eulerDegree_mul_of_smooth, hQdeg]
  change -22 + LineBundleClass.eulerDegree K (M ^ 11) = 22
  rw [hMD]
  norm_num

end
end EPI.Incidence.Coble.ActualSecondGeometry
