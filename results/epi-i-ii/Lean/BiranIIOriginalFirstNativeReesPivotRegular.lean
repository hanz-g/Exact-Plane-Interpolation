import BiranIIOriginalFirstNativeReesOverlapRatios
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! Cancel the true original pivot before taking the exceptional
quotient. This works on every original native degree-one chart. -/
namespace BiranII.OriginalFirstNativeReesPivotRegular
open HomogeneousLocalization
open BiranII.OriginalFirstNativeReesOverlapRatios
set_option autoImplicit false
noncomputable section
universe u

variable {S : Type u} [CommRing S] (J : Ideal S) {a b : S} (ha : a ∈ J) (hb : b ∈ J)
local notation "G" => (reesAlgebra.grade J)
local notation "m" h:arg => (reesAlgebra.monomialDegreeOne h)

theorem actual_first_native_rees_pivot_regular_and_ratio_product :
    let H := Away G (m ha)
    let c : S →+* H := algebraMap S H
    IsLeftRegular (c a) ∧ c a * firstNativeReesRatio J ha hb = c b := by
  intro H c
  let L := Localization.Away a
  let B := Ideal.affineBlowup J a L
  let e : H ≃ₐ[S] B := reesAlgebra.awayEquivAffineBlowup L ha
  let f : H →ₐ[S] B := e.toAlgHom
  have hc (b : S) : f (c b) = algebraMap S B b := by
    change f (algebraMap S H b) = algebraMap S B b
    exact AlgHom.commutes f b
  have hreg : IsLeftRegular (algebraMap S B a) :=
    (Ideal.isRegular_algebraMap_affineBlowup (I := J) (a := a) (S := L)).left
  constructor
  · intro x y h
    apply e.injective
    change f x = f y
    apply hreg
    simpa only [map_mul, hc] using congrArg f h
  · let u : B := ⟨TauCeti.Localization.divBy b a, Ideal.divBy_mem_affineBlowup hb⟩
    have hRead : f (firstNativeReesRatio J ha hb) = u :=
      reesAlgebra.awayEquivAffineBlowup_apply_mk_monomialDegreeOne L ha hb
    have hProd : algebraMap S B a * u = algebraMap S B b :=
      Ideal.algebraMap_mul_algHom_divBy (I := J) (a := a) (S := L) (AlgHom.id S B) hb
    apply e.injective
    change f (c a * firstNativeReesRatio J ha hb) = f (c b)
    rw [map_mul, hc, hRead, hc]
    exact hProd

end
end BiranII.OriginalFirstNativeReesPivotRegular
