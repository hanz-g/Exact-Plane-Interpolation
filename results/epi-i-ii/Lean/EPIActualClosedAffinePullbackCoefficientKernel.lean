import BiranIISecondClosedFiberAffineIdealReadback

/-! An already fixed Cartesian square of affine schemes reads the
kernel of the unchanged closed ideal after the unchanged coefficient
map. This is the converse direction to constructing a pullback from
the quotient, and does not choose a substitute affine scheme. -/
noncomputable section
namespace EPI.ActualClosedAffinePullbackCoefficientKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_Spec_pullback_ideal_of_closed_affine
    {R A B C : CommRingCat.{u}} (c : R ⟶ A) (r : R ⟶ B) (q : A ⟶ C)
    (t : Spec C ⟶ Spec B) (hr : IsClosedImmersion (Spec.map r))
    (H : IsPullback (Spec.map q) t (Spec.map c) (Spec.map r)) :
    (Spec.map q).ker =
      ofIdealTop (((RingHom.ker r.hom).map c.hom).map (Scheme.ΓSpecIso A).inv.hom) := by
  let _ : IsClosedImmersion (Spec.map r) := hr
  let e := H.isoPullback
  have he : (Spec.map q).ker = (pullback.fst (Spec.map c) (Spec.map r)).ker :=
    (congrArg (fun g => g.ker) H.isoPullback_hom_fst.symm).trans
      (Scheme.Hom.ker_comp_of_isIso e.hom (pullback.fst (Spec.map c) (Spec.map r)))
  exact he.trans ((ker_fst_of_isClosedImmersion (Spec.map r) (Spec.map c)).trans
    ((congrArg (fun I => I.comap (Spec.map c)) (Scheme.Hom.ker_Spec_map r)).trans
      (comap_ofIdealTop_map_ΓSpecIso_inv c (RingHom.ker r.hom))))

end EPI.ActualClosedAffinePullbackCoefficientKernel
