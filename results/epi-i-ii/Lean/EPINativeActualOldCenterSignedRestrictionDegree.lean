import EPIPaperIActualOldCenterSignedPicardClass
import EPI.SeamIntegralFiberThree
import EPIPaperICommonLatticePairing

/-! On the very same original old centre V of the simultaneous
smoothing, the degree of the restriction of the actual marked signed
class is its exact marked pairing with J. In particular its own
conormal is the actual degree-four line. No alternative chosen curve,
no numerical-only replacement of the centre. -/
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
open TauCeti.AlgebraicGeometry.Chow
attribute [local instance] Hartogs.over

theorem actual_original_old_center_signed_degree
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (D : Div) :
    let _ : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
    LineBundleClass.eulerDegree K
      (LineBundleClass.pullback (FiberEquation.center V).subschemeι
        (Lattice.signed (sites_injective e) D)) = pair D EPI.Incidence.Coble.J := by
  intro overC
  let I := FiberEquation.center V
  let : I.subscheme.Over (Spec (.of K)) := overC
  let hI := alpha_actual_center_effectiveCartier a h
  let : IsIntegral I.subscheme := IntegralFiber.integral_center a
  let : (central e).IsProjectiveOver K := CentreCohomology.projective (specialList e)
  have hd := hI.topologicalKrullDim_subscheme_le (d:=1)
    (CentreCohomology.dimension h.apart).le
  have hcmp := classIntersectionNumber_inv_mk_toInvertibleSheaf K I hI hd
    (Lattice.signed (sites_injective e) D)
  unfold LineBundleClass.intersectionNumber at hcmp
  have hCenter : (mk hI.toInvertibleSheaf)⁻¹ =
      Lattice.signed (sites_injective e) EPI.Incidence.Coble.J := by
    rw [actual_original_old_center_signed_picard_class a h, Lattice.signed_neg]
    exact inv_inv (show LineBundleClass (central e) from Lattice.signed (sites_injective e) EPI.Incidence.Coble.J)
  rw [hCenter] at hcmp
  exact hcmp.symm.trans ((Lattice.signed_intersection (sites_injective e)
    EPI.Incidence.Coble.J D).trans (EPI.Incidence.Coble.commute _ _))

theorem actual_original_old_center_conormal_degree
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    let _ : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
    ((InvertibleSheaf.pullback (FiberEquation.center V).subschemeι).obj
      (alpha_actual_center_effectiveCartier a h).toInvertibleSheaf).eulerDegree K = 4 := by
  intro overC
  let : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := overC
  have hD := actual_original_old_center_signed_degree a h (-EPI.Incidence.Coble.J)
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
    actual_original_old_center_signed_picard_class a h]
  exact hD.trans (by
    rw [EPI.Incidence.Coble.pair_neg, EPI.Incidence.Coble.marked_J,
      EPI.Incidence.Coble.pair_scale, EPI.Incidence.Coble.scale_pair,
      EPI.Incidence.Coble.canonical_square]
    norm_num)

end
end EPI.Incidence.Coble.ActualSecondGeometry
