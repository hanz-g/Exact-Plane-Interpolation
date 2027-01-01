import TauCeti.RingTheory.ReesAlgebra.AffineBlowup
import Mathlib.RingTheory.Flat.Localization

/-! Native pruned affine τ uniqueness before introducing the tensor model. -/
namespace BiranII.OriginalNativePrunedTauUniqueness
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable {A : Type u} [CommRing A]
variable (J : Ideal (Polynomial A)) (d : A)
local notation "T" => (Polynomial.X : Polynomial A)
local notation "H" => Ideal.affineBlowup J T (Localization.Away T)
local notation "i" => (algebraMap (Polynomial A) H)
local notation "m" => (i (Polynomial.C d))
local notation "N" => Localization.Away m
local notation "j" => (algebraMap H N)

theorem actual_pruned_tau_coefficient_regular : IsLeftRegular (j (i T)) := by
  have h : IsRegular (i T) :=
    Ideal.isRegular_algebraMap_affineBlowup (I := J) (a := T) (S := Localization.Away T)
  exact isLeftRegular_iff.mpr (h.left.isSMulRegular.of_isLocalization N (Submonoid.powers m))

theorem actual_pruned_tau_endomorphism_of_coefficient
    (g : N →+* N) (hh : g.comp ((j).comp i) = (j).comp i) : g = RingHom.id N := by
  let c : Polynomial A →+* N := (j).comp i
  let _ : Algebra (Polynomial A) N := c.toAlgebra
  let G : H →ₐ[Polynomial A] N :=
    { g.comp j with commutes' := fun z => RingHom.congr_fun hh z }
  let K : H →ₐ[Polynomial A] N := { j with commutes' := fun _ => rfl }
  have hGK : G = K :=
    Ideal.affineBlowup_algHom_ext (I := J) (a := T) (S := Localization.Away T)
      (actual_pruned_tau_coefficient_regular J d)
  apply IsLocalization.ringHom_ext (Submonoid.powers m)
  change g.comp j = j
  exact congrArg (fun f : H →ₐ[Polynomial A] N => f.toRingHom) hGK

end
end BiranII.OriginalNativePrunedTauUniqueness
