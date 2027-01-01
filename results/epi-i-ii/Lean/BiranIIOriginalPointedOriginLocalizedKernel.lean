import BiranIIOriginalPointedOriginDenominator
import Mathlib.RingTheory.Localization.Away.Basic

namespace BiranII.OriginalPointedOriginLocalizedKernel
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalPointedOriginQuotient BiranII.OriginalPointedOriginDenominator
set_option autoImplicit false
noncomputable section
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

section
variable (rho : A →ₐ[k] k) (g : A) (h : rho g = 1)

def selectedPrunedResidue : Localization.Away g →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom g (f := rho)
    (show IsUnit (rho g) from h.symm ▸ isUnit_one)

theorem selected_pruned_residue_original (x : A) :
    selectedPrunedResidue rho g h (algebraMap A (Localization.Away g) x) = rho x :=
  IsLocalization.Away.lift_eq g (show IsUnit (rho g) from h.symm ▸ isUnit_one) x

theorem pruned_ker_of_annihilated_mod_ideal (J : Ideal A) (hJ : J ≤ RingHom.ker rho.toRingHom)
    (hgJ : ∀ x ∈ RingHom.ker rho.toRingHom, g * x ∈ J) :
    RingHom.ker (selectedPrunedResidue rho g h).toRingHom =
      J.map (algebraMap A (Localization.Away g)) := by
  let L := Localization.Away g
  let j : A →+* L := algebraMap A L
  let r : L →ₐ[k] k := selectedPrunedResidue rho g h
  let Jg : Ideal L := J.map j
  change RingHom.ker r.toRingHom = Jg
  apply le_antisymm
  · intro z hz
    obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj g z
    change z * j g ^ n = j x at hx
    have hz0 : r z = 0 := RingHom.mem_ker.mp hz
    have hread : r (j x) = rho x := selected_pruned_residue_original rho g h x
    have hx0 : rho x = 0 := by
      calc
        rho x = r (j x) := hread.symm
        _ = r (z * j g ^ n) := congrArg r hx.symm
        _ = 0 := by rw [map_mul, hz0, zero_mul]
    have hmul : j (g * x) ∈ Jg :=
      Ideal.mem_map_of_mem j (hgJ x (RingHom.mem_ker.mpr hx0))
    have hmul' : j x * j g ∈ Jg := by
      simpa only [map_mul, mul_comm (j g) (j x)] using hmul
    have hug : IsUnit (j g) := IsLocalization.Away.algebraMap_isUnit g
    have hxJ : j x ∈ Jg := (Jg.mul_unit_mem_iff_mem hug).mp hmul'
    have hzJ : z * j g ^ n ∈ Jg := (congrArg (fun w : L => w ∈ Jg) hx).mpr hxJ
    exact (Jg.mul_unit_mem_iff_mem (hug.pow n)).mp hzJ
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    apply RingHom.mem_ker.mpr
    exact (selected_pruned_residue_original rho g h x).trans (RingHom.mem_ker.mp (hJ hx))

end

variable (coord : MvPolynomial (Fin 2) k →ₐ[k] A) (rho : A →ₐ[k] k)
variable [Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))]

theorem actual_pruned_origin_residue_kernel
    (atOrigin : ∀ a : Fin 2, rho (coord (MvPolynomial.X a)) = 0) :
    ∃ (d : A) (hd : rho d = 1),
      RingHom.ker (selectedPrunedResidue rho d hd).toRingHom =
        (selectedOriginIdeal coord).map (algebraMap A (Localization.Away d)) := by
  obtain ⟨d, hd, hD⟩ := original_selected_origin_denominator coord rho atOrigin
  exact ⟨d, hd, pruned_ker_of_annihilated_mod_ideal rho d hd (selectedOriginIdeal coord)
    (selected_origin_ideal_le_named_mark coord rho atOrigin) hD⟩

end
end BiranII.OriginalPointedOriginLocalizedKernel
