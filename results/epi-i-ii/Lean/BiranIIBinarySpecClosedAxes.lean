import EPINativeClosedSubschemeTransport
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import BiranIISurjectiveKernelSquare

/-! Scheme-theoretic union and intersection of the two exact closed
axes of the same affine chart, with fixed quotient arrows. -/
namespace BiranII.BinarySpecClosedAxes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {R : Type u} [CommRing R] (A B : Ideal R)
local notation "imm" I:arg => (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))


theorem spec_quotient_kernel_inf:
    (imm (A ⊓ B)).ker = (imm A).ker ⊓ (imm B).ker := by
  let X := Spec (CommRingCat.of R)
  let f : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  have hTop (L : Ideal Γ(X, ⊤)) :
      (Scheme.IdealSheafData.ofIdealTop L).ideal f = L :=
    (Scheme.IdealSheafData.equivOfIsAffine (X := X)).apply_symm_apply L
  have h (K : Ideal R) : (imm K).ker.ideal f = K.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom := by
    rw [Scheme.ker_of_isAffine (imm K), hTop, EPI.NativeClosedSubschemeTransport.spec_top_kernel_comap,
      CommRingCat.hom_ofHom, Ideal.mk_ker]
  apply Scheme.IdealSheafData.ext_of_isAffine
  change (imm (A ⊓ B)).ker.ideal f = ((imm A).ker ⊓ (imm B).ker).ideal f
  rw [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, h, Ideal.comap_inf, h, h]

theorem spec_quotient_sup_cartesian :
    let l : R ⧸ A →+* R ⧸ A ⊔ B := DoubleQuot.quotLeftToQuotSup A B
    let r : R ⧸ B →+* R ⧸ A ⊔ B := Ideal.Quotient.factor le_sup_right
    IsPullback (Spec.map (CommRingCat.ofHom l)) (Spec.map (CommRingCat.ofHom r))
      (imm A) (imm B) := by
  intro l r
  have hl : Function.Surjective l := by
    intro y
    obtain ⟨x, rfl⟩ := (Ideal.Quotient.mk_surjective (I := A ⊔ B)) y
    exact ⟨Ideal.Quotient.mk A x, rfl⟩
  have h : l.comp (Ideal.Quotient.mk A) = r.comp (Ideal.Quotient.mk B) :=
    RingHom.ext (fun _ => rfl)
  have hK : Ideal.map (Ideal.Quotient.mk A) (RingHom.ker (Ideal.Quotient.mk B)) =
      RingHom.ker l := by
    rw [Ideal.mk_ker]
    exact (DoubleQuot.ker_quotLeftToQuotSup A B).symm
  have H := BiranII.SurjectiveKernelSquare.isPushout_of_surjective_ker_map
    (Ideal.Quotient.mk A) (Ideal.Quotient.mk B) l r Ideal.Quotient.mk_surjective hl h hK
  exact isPullback_SpecMap_of_isPushout _ _ _ _ H

end
end BiranII.BinarySpecClosedAxes
