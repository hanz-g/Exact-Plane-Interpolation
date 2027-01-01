/- The section pullback calculation is adapted from
TauCeti.AlgebraicGeometry.IdealSheaf.Pullback (Apache-2.0). Only the ideal-module and affine
Spec APIs are used. -/
import BiranIIOriginalFirstNativeExceptionalFrame
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The exceptional ideal on the same native Rees Proj is pulled back
from the original affine center. Its actual chart ideal and the
structural coefficients are compared without another blowup model. -/
namespace BiranII.OriginalFirstNativeExceptionalIdealSheaf
open CategoryTheory AlgebraicGeometry
open HomogeneousLocalization reesAlgebra
open BiranII.OriginalFirstNativeExceptionalFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {A : Type u} [CommRing A] (J : Ideal A)

def firstNativeExceptionalIdealSheaf : (Proj (grade J)).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker.comap
    (Proj.toSpecCoeff (R := A) (grade J))

theorem actual_first_native_exceptional_ideal_on_affine_pivot
    {a : A} (ha : a ∈ J) :
    let B := firstNativeExceptionalFrameRing J ha
    let c := firstNativeExceptionalFrameCoeff J ha
    let j := Proj.awayι (grade J) (monomialDegreeOne ha) (monomialDegreeOne_mem_grade ha)
      Nat.one_pos
    (firstNativeExceptionalIdealSheaf J).comap j =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span
        ({(Scheme.ΓSpecIso (CommRingCat.of B)).inv (c a)} : Set Γ(Spec (CommRingCat.of B), ⊤))) := by
  intro B c j
  have hj : j ≫ Proj.toSpecCoeff (R := A) (grade J) = Spec.map (CommRingCat.ofHom c) :=
    Proj.awayι_toSpecCoeff (grade J) (monomialDegreeOne_mem_grade ha) Nat.one_pos
  rw [firstNativeExceptionalIdealSheaf, ← Scheme.IdealSheafData.comap_comp, hj,
    Scheme.Hom.ker_Spec_map, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
  change Scheme.IdealSheafData.ofIdealTop (((Ideal.Quotient.mk J).ker.map c).map
    (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom) = _
  rw [Ideal.mk_ker, actual_first_native_exceptional_frame_principal, Ideal.map_span,
    Set.image_singleton]

end
end BiranII.OriginalFirstNativeExceptionalIdealSheaf
