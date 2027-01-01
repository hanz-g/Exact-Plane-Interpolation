import BiranIINativeClosedOverIdentityIso
import BiranIINativeSelectedAttachingHyperplanePullback

/-! The true selected attaching closed subscheme in the actual bubble
maps isomorphically to the canonical retained-label projective line.
The original blowdown, plane map, and inclusion are preserved, and
the genuine weighted ideal is a unit on this same subscheme. -/
namespace BiranII.NativeSelectedAttachingClosedIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.NativeSelectedAttachingHyperplanePullback
open BiranII.NativeClosedOverIdentityIso
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)
local notation "jL" => (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)))

theorem actual_native_selected_attaching_closed_iso
    {B E : Scheme.{u}} (b : B ⟶ E) (w : E ⟶ Proj GP) [IsIso w]
    (D H : B.IdealSheafData) (hD : ((Scheme.Hom.ker jL).comap w).comap b = D)
    (W : E.Opens) (off : W.toScheme ⟶ B)
    (HO : IsPullback (𝟙 W.toScheme) off W.ι b)
    (hW : (((Scheme.Hom.ker jL).comap w).support : Set ↥E) ⊆ W)
    (hH : H.comap off = ⊤) :
    ∃ e : D.subscheme ≅ Proj GL,
      e.hom ≫ jL = (D.subschemeι ≫ b) ≫ w ∧
      H.comap D.subschemeι = ⊤ := by
  subst D
  let J := (Scheme.Hom.ker jL).comap w
  obtain ⟨_q,eD,_hq,hRead,_hFactor⟩ :=
    actual_native_closed_over_identity_iso b J W off HO hW
  obtain ⟨eE,HE⟩ := actual_native_selected_attaching_hyperplane_pullback k w
  let e := eD ≪≫ eE
  have hE : eE.hom ≫ jL = J.subschemeι ≫ w := HE.w.symm
  have he : e.hom ≫ jL = ((J.comap b).subschemeι ≫ b) ≫ w := by
    change (eD.hom ≫ eE.hom) ≫ jL = _
    rw [Category.assoc,hE,← Category.assoc,hRead]
  exact ⟨e,he,actual_native_closed_over_identity_ideal_unit b J W off HO hW H hH⟩

end
end BiranII.NativeSelectedAttachingClosedIso
