import EPIPaperIActualOriginalFirstStrictSexticWeightedTensorInverse
import EPIAlphaOriginalSecondBlowupSeam
import EPIPaperICommonLatticeDegree

/-! The actual old sextic center in the simultaneous first marked family
has ideal class O(-J), in the *same* old marked Picard lattice. Consequently
the actual second exceptional ideal has this class on the actual old
surface lift. This is the vertical correction in the old Tate multiplier,
not a new choice of plane sextic. -/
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

private theorem old_J_nonnegative : Nonnegative EPI.Incidence.Coble.J := by
  exact ⟨by decide,fun _ => by change (0:ℤ) ≤ 2; decide⟩

theorem actual_original_old_center_signed_picard_class
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    mk (alpha_actual_center_effectiveCartier a h).toInvertibleSheaf =
      Lattice.signed (sites_injective e) (-EPI.Incidence.Coble.J) := by
  let i := sites_injective e
  let d : Separated (specialList e) := separate i
  let p := down (specialList e)
  let I := FiberEquation.sextic V
  let C := FiberEquation.center V
  let H := ExceptionalWeight.weight (specialList e) (ordersOf EPI.Incidence.Coble.J)
  let hI : I.IsEffectiveCartier :=
    actual_original_first_homogeneous_plane_ideal_cartier K V.sextic.degree V.sextic.nonzero
  let hC : C.IsEffectiveCartier := alpha_actual_center_effectiveCartier a h
  let hH : H.IsEffectiveCartier := ExceptionalWeight.cartier d _
  have hProduct : I.comap p = H * C := FiberEquation.center_factor V d
  let hIC : (I.comap p).IsEffectiveCartier :=
    hProduct.symm ▸ TauCeti.isEffectiveCartier_mul hH hC
  have hcover : (⨆ j : ULift.{u} (Fin (2+1)),
      Proj.basicOpen (graded K 2) (MvPolynomial.X j.down)) = ⊤ := by
    have r := ProjCoordinates.open_union K 2
    simp only [ProjCoordinates.inclusion_range] at r
    exact top_unique (r.ge.trans (iSup_le (fun j => le_iSup
      (fun k : ULift.{u} (Fin (2+1)) => SectionCurve.patch (R:=K) k.down) (ULift.up j))))
  let N : InvertibleSheaf (ProjectiveMarks.Plane K) :=
    ⟨Proj.twistingSheaf (graded K 2) (-6),
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun j : ULift.{u} (Fin (2+1)) => MvPolynomial.X j.down)
        (fun j => lin K j.down) hcover (-6)⟩
  have hN : mk N = (mk (Oplus K 2 6))⁻¹ := by
    have q := Proj.lineBundleClass_twistingSheaf_eq_zpow (𝒜:=graded K 2)
      (fun j : ULift.{u} (Fin (2+1)) => MvPolynomial.X j.down)
      (fun j => lin K j.down) hcover (-6)
    change mk N = mk (Oplus K 2 1) ^ (-6 : ℤ) at q
    rw [Lattice.plane_power K 6,← zpow_neg]
    exact q
  obtain ⟨u,_⟩ := actual_original_first_homogeneous_ideal_is_negative_twist
    K V.sextic.degree V.sextic.nonzero
  have hIclass : mk hI.toInvertibleSheaf = mk N := mk_eq_mk_iff.mpr ⟨u.symm⟩
  have hProd : LineBundleClass.pullback p (mk hI.toInvertibleSheaf) =
      mk hH.toInvertibleSheaf * mk hC.toInvertibleSheaf :=
    (hI.pullback_mk_toInvertibleSheaf (g:=p) hIC).trans
      (Lattice.exceptional_add hH hC hIC hProduct)
  have hEq : ((show LineBundleClass (Surface (specialList e)) from mk (total (site (point e)) 6)))⁻¹ =
      mk hH.toInvertibleSheaf * mk hC.toInvertibleSheaf := by
    rw [hIclass,hN,LineBundleClass.pullback_inv,LineBundleClass.pullback_mk] at hProd
    exact hProd
  have hSol : mk hC.toInvertibleSheaf =
      ((show LineBundleClass (Surface (specialList e)) from mk (total (site (point e)) 6)) * mk hH.toInvertibleSheaf)⁻¹ := by
    calc
      _ = (mk hH.toInvertibleSheaf)⁻¹ *
          (mk hH.toInvertibleSheaf * mk hC.toInvertibleSheaf) := by
        rw [← mul_assoc,inv_mul_cancel,one_mul]
      _ = (mk hH.toInvertibleSheaf)⁻¹ * ((show LineBundleClass (Surface (specialList e)) from mk (total (site (point e)) 6)))⁻¹ :=
        congrArg ((mk hH.toInvertibleSheaf)⁻¹ * ·) hEq.symm
      _ = _ := (mul_inv_rev _ _).symm
  rw [Lattice.signed_neg i EPI.Incidence.Coble.J,Lattice.signed_of_nonneg i old_J_nonnegative]
  exact hSol

theorem actual_second_exceptional_old_signed_picard_class
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    LineBundleClass.pullback (alphaActualSecondOldLift a h)
      (mk (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf) =
      Lattice.signed (sites_injective e) (-EPI.Incidence.Coble.J) := by
  let j := alphaActualSecondOldLift a h
  let I := alphaActualSecondExceptionalIdeal V t
  let hI : I.IsEffectiveCartier := alpha_actual_second_exceptional_cartier
  let hC := alpha_actual_center_effectiveCartier a h
  have he : I.comap j = FiberEquation.center V :=
    alpha_actual_second_seam_ideal a h
  let hp : (I.comap j).IsEffectiveCartier := he.symm ▸ hC
  exact (hI.pullback_mk_toInvertibleSheaf (g:=j) hp).trans
    ((mk_toInvertibleSheaf_congr hp hC he).trans
      (actual_original_old_center_signed_picard_class a h))

end
end EPI.Incidence.Coble.ActualSecondGeometry
