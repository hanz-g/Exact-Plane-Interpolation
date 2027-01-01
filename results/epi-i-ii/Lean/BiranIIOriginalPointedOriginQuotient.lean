import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.AlgebraicGeometry.Morphisms.Etale

namespace BiranII.OriginalPointedOriginQuotient
open AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

variable (coord : MvPolynomial (Fin 2) k →ₐ[k] A)

def selectedOriginIdeal : Ideal A :=
  Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))

abbrev SelectedOriginQuotient := A ⧸ selectedOriginIdeal coord

local notation "J" => selectedOriginIdeal coord
local notation "Q" => SelectedOriginQuotient coord

variable (rho : A →ₐ[k] k)

theorem selected_origin_ideal_le_named_mark
    (atOrigin : ∀ a : Fin 2, rho (coord (MvPolynomial.X a)) = 0) :
    J ≤ RingHom.ker rho.toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact RingHom.mem_ker.mpr (atOrigin a)

def selectedOriginResidue
    (atOrigin : ∀ a : Fin 2, rho (coord (MvPolynomial.X a)) = 0) : Q →ₐ[k] k :=
  Ideal.Quotient.liftₐ J rho (fun _x hx =>
    RingHom.mem_ker.mp (selected_origin_ideal_le_named_mark coord rho atOrigin hx))

theorem selected_origin_residue_mk
    (atOrigin : ∀ a : Fin 2, rho (coord (MvPolynomial.X a)) = 0) (x : A) :
    selectedOriginResidue coord rho atOrigin (Ideal.Quotient.mk J x) = rho x :=
  Ideal.Quotient.lift_mk _ _ _

theorem named_mark_comp_coordinate_constant
    (atOrigin : ∀ a : Fin 2, rho (coord (MvPolynomial.X a)) = 0) :
    rho.toRingHom.comp coord.toRingHom = (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) k →+* k) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change rho (coord (MvPolynomial.C c)) = MvPolynomial.constantCoeff (MvPolynomial.C c)
    exact (congrArg rho (coord.commutes c)).trans
      ((rho.commutes c).trans (MvPolynomial.constantCoeff_C (Fin 2) c).symm)
  · intro a
    change rho (coord (MvPolynomial.X a)) = MvPolynomial.constantCoeff (MvPolynomial.X a)
    exact (atOrigin a).trans (MvPolynomial.constantCoeff_X k a).symm

theorem selected_origin_quotient_coordinate_constant :
    (Ideal.Quotient.mk J).comp coord.toRingHom =
      (algebraMap k Q).comp (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) k →+* k) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change Ideal.Quotient.mk J (coord (MvPolynomial.C c)) =
      algebraMap k Q (MvPolynomial.constantCoeff (MvPolynomial.C c))
    exact (congrArg (Ideal.Quotient.mk J) (coord.commutes c)).trans
      ((Ideal.Quotient.mk_algebraMap k J c).trans
        (congrArg (algebraMap k Q) (MvPolynomial.constantCoeff_C (Fin 2) c)).symm)
  · intro a
    have ha : coord (MvPolynomial.X a) ∈ J := Ideal.subset_span ⟨a, rfl⟩
    change Ideal.Quotient.mk J (coord (MvPolynomial.X a)) =
      algebraMap k Q (MvPolynomial.constantCoeff (MvPolynomial.X a))
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr ha).trans
      (((congrArg (algebraMap k Q) (MvPolynomial.constantCoeff_X k a)).trans
        (map_zero (algebraMap k Q))).symm)

end
end BiranII.OriginalPointedOriginQuotient
