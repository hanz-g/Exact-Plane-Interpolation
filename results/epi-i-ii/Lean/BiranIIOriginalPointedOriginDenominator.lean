import BiranIIOriginalPointedOriginQuotient
import Mathlib.RingTheory.Unramified.Finite

namespace BiranII.OriginalPointedOriginDenominator
open AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

open BiranII.OriginalPointedOriginQuotient

variable (coord : MvPolynomial (Fin 2) k →ₐ[k] A)

local notation "J" => selectedOriginIdeal coord
local notation "Q" => SelectedOriginQuotient coord

variable (rho : A →ₐ[k] k)

variable [hEtale : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))]
local notation "M" => MvPolynomial (Fin 2) k

theorem original_selected_origin_denominator
    (atOrigin : ∀ a : Fin 2, rho (coord (MvPolynomial.X a)) = 0) :
    ∃ g : A, rho g = 1 ∧ ∀ x ∈ RingHom.ker rho.toRingHom, g * x ∈ J := by
  let _ : Algebra M A := coord.toRingHom.toAlgebra
  let _ : Algebra M k := (MvPolynomial.constantCoeff : M →+* k).toAlgebra
  have heA : coord.toRingHom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp hEtale
  let _ : Algebra.Etale M A := heA
  let f : A →ₐ[M] Q := Ideal.Quotient.mkₐ M J
  let s : A →ₐ[M] Q :=
    { toRingHom := (algebraMap k Q).comp rho.toRingHom
      commutes' := fun z => by
        change algebraMap k Q (rho (coord z)) = Ideal.Quotient.mk J (coord z)
        exact (congrArg (algebraMap k Q)
          (RingHom.congr_fun (named_mark_comp_coordinate_constant coord rho atOrigin) z)).trans
          (RingHom.congr_fun (selected_origin_quotient_coordinate_constant coord) z).symm }
  let r : Q →ₐ[M] k :=
    { toRingHom := (selectedOriginResidue coord rho atOrigin).toRingHom
      commutes' := fun z => by
        change selectedOriginResidue coord rho atOrigin (Ideal.Quotient.mk J (coord z)) =
          MvPolynomial.constantCoeff z
        exact (selected_origin_residue_mk coord rho atOrigin (coord z)).trans
          (RingHom.congr_fun (named_mark_comp_coordinate_constant coord rho atOrigin) z) }
  have hr : r.comp f = r.comp s := by
    apply AlgHom.ext
    intro x
    change selectedOriginResidue coord rho atOrigin (Ideal.Quotient.mk J x) =
      selectedOriginResidue coord rho atOrigin (algebraMap k Q (rho x))
    exact (selected_origin_residue_mk coord rho atOrigin x).trans
      ((selectedOriginResidue coord rho atOrigin).commutes (rho x)).symm
  let e := Algebra.FormallyUnramified.equalizerIdempotent f s
  have he : r e = 1 :=
    (Algebra.FormallyUnramified.map_equalizerIdempotent f s r).trans
      (Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff.mpr hr)
  obtain ⟨g, hg⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective (Ideal.Quotient.mk J)) e
  refine ⟨g, ?_, ?_⟩
  · have hg' : r (Ideal.Quotient.mk J g) = rho g :=
      selected_origin_residue_mk coord rho atOrigin g
    exact hg'.symm.trans ((congrArg r hg).trans he)
  · intro x hx
    have hxe := Algebra.FormallyUnramified.apply_mul_equalizerIdempotent f s x
    change Ideal.Quotient.mk J x * e = algebraMap k Q (rho x) * e at hxe
    have hzero : rho x = 0 := RingHom.mem_ker.mp hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    calc
      Ideal.Quotient.mk J (g * x) = (Ideal.Quotient.mk J x) * e :=
        ((map_mul (Ideal.Quotient.mk J) g x).trans
          (congrArg (fun y : Q => y * Ideal.Quotient.mk J x) hg)).trans (mul_comm _ _)
      _ = 0 := hxe.trans (by rw [hzero, map_zero, zero_mul])

end
end BiranII.OriginalPointedOriginDenominator
