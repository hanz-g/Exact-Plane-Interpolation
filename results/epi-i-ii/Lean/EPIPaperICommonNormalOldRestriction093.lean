import EPIPaperICommonNormalOldCorrection093
import EPIPaperICommonNormalDiskPencil093

/-! Paper I, Section 2. The old formula for every signed class on the same transverse marked family. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open Hartogs ProjectiveMarks TwoWeights ActualSecondGeometry
open Scheme.IdealSheafData
open PlaneBase BlowBase BlowCenter
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! Compute the sign and all ten multiplicities in the signed Picard lattice. -/
open Lattice
variable (d : Function.Injective v) (C : Realized K (strict v J))

theorem sextic_sign :
    mk C.cartier.toInvertibleSheaf = signed d (-J) := by
  have e : (mk C.cartier.toInvertibleSheaf)⁻¹ = signed d J :=
    (equation_class d C).trans (signed_of_nonneg d (A:=J) (by simp [Nonnegative,J])).symm
  rw [signed_neg]
  exact (inv_inv (mk C.cartier.toInvertibleSheaf)).symm.trans (congrArg Inv.inv e)

theorem old_shift (D : Div) :
    (show LineBundleClass (Surface (coordinates v)) from signed d D) * (mk C.cartier.toInvertibleSheaf) ^ Kdot D =
      signed d (D + (2 * Kdot D) • canonical) := by
  have q : -J = (2:ℤ) • canonical := by rw [marked_J,neg_smul,neg_neg]
  have m : (signed d (-J)) ^ Kdot D = signed d ((2*Kdot D) • canonical) := by
    rw [q,← signed_scale,smul_smul,mul_comm (Kdot D) 2]
  rw [sextic_sign d C]
  exact (congrArg (fun z : LineBundleClass (general v) => signed d D * z) m).trans
    (signed_add d D _).symm
end

section
/-! The actual corrected invertible sheaf restricts to the reflected signed class on the old component. -/
open Lattice
variable (d : Function.Injective v) (C : Realized K (strict v J))
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} (a : Separated W)
  (σ : R →+* K) (j : Surface (coordinates v) ⟶ Surface W) [IsClosedImmersion j]
  (h : FiberEquation.Over W σ (coordinates v) j)
include h

theorem old_formula (D : Div) :
    LineBundleClass.pullback (oldEmbedding C.ideal j C.cartier)
        (mk (corrected (totalCentre C.ideal j) (actualRelativeMarkedWholeLine a D) (Kdot D))) =
      signed d (D + (2 * Kdot D) • canonical) := by
  have e : LineBundleClass.pullback j (mk (actualRelativeMarkedWholeLine a D)) = signed d D :=
    (actual_relative_whole_line_pullback_class a σ j h D).trans
      (actual_relative_whole_field_class d h.apart D)
  exact (corrected_old C.ideal j C.cartier _ _).trans
    ((congrArg (fun x => x * (mk C.cartier.toInvertibleSheaf) ^ Kdot D) e).trans
      (old_shift d C D))

theorem old_restriction (D : Div) :
    Nonempty ((Scheme.Modules.pullback (oldEmbedding C.ideal j C.cartier)).obj
      (corrected (totalCentre C.ideal j) (actualRelativeMarkedWholeLine a D) (Kdot D)).obj ≅
        (whole d (D + (2 * Kdot D) • canonical)).obj) := by
  have e := (old_formula d C a σ j h D).trans (whole_class d _).symm
  rw [LineBundleClass.pullback_mk,mk_eq_mk_iff] at e
  exact e
end

section
/-! The same marked disk gives the same parameter row and the old restriction for all marked classes. -/
open Transverse EPI.Incidence.Coble.Normal EPI.ExtRow.Thickening
variable {f : EPIOneMarkedRees.R K} (d : Function.Injective v) (C : Realized K (strict v J))

/-- Reuse the chosen disk and the marked central embedding. In
particular it works simultaneously for all integral marked classes. -/
theorem old_on_disk {S : C.rows → Prop} (r : InDisk v f C S) :
    ∃ w : Motion K, ¬ sexticLift v f w ∧ Flat (BlowCenter.family (diskMarks v w)) ∧
      ∃ (j : Surface (coordinates v) ⟶ Surface (diskMarks v w))
        (_hj : IsClosedImmersion j),
        FiberEquation.Over (diskMarks v w) PowerSeries.constantCoeff (coordinates v) j ∧
        AtParameter C j (baseScalar (BlowCenter.family (diskMarks v w)) PowerSeries.X) S ∧
        ∀ D : Div,
          Nonempty ((Scheme.Modules.pullback (oldEmbedding C.ideal j C.cartier)).obj
            (corrected (totalCentre C.ideal j) (actualRelativeMarkedWholeLine (arc_separated v w d) D)
              (Kdot D)).obj ≅ (Lattice.whole d (D + (2 * Kdot D) • canonical)).obj) := by
  obtain ⟨w,hw,_,p,j,b,a,hj,t⟩ := r
  have h := marked_fibre (arc_separated v w d) _ (arc_special v w) j b a
  exact ⟨w,hw,p,j,hj,h,t,old_restriction d C _ _ j h⟩
end

end
end EPI.Incidence.Coble.NormalPencil
