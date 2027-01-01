import EPIPaperICobleSecondNativeExceptionalQuotient
import Mathlib.LinearAlgebra.Span.Basic

/-! Affine bases of the actual ideal powers on the genuine native charts,
and their power transition in the same native overlap ring. No
identification with a global twisting sheaf is asserted. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open BiranII
open scoped AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (J : Ideal A) (t : actualReesIndex J)

/-- In the actual chart ring the extension of the centre's n-th power
is free with its n-th exceptional generator as basis. -/
theorem nativeExceptionalPower_frame [IsDomain A] (n : ℕ) :
    let B := actualReesChart J t
    let P := (J ^ n).map (algebraMap A B)
    ∃ e : B ≃ₗ[B] P, ∀ x : B,
      (e x : B) = x * (algebraMap A B t.val) ^ n := by
  let B := actualReesChart J t
  let S := Localization.Away t.val
  let _ : IsDomain S := IsLocalization.Away.isDomain S t.property.2
  let H := J.affineBlowup t.val S
  let E := reesActualChartToAffineBlowup J t
  let F : B →ₐ[A] S := H.val.comp E.toAlgHom
  have hF : Function.Injective F := Subtype.val_injective.comp E.injective
  let _ : IsDomain B := Function.Injective.isDomain F.toRingHom hF
  let P : Ideal B := (J ^ n).map (algebraMap A B)
  let c : B := (algebraMap A B t.val) ^ n
  have hP : P = Ideal.span (Set.singleton c) := actualReesChart_power_principal J t n
  have hc : c ≠ 0 := pow_ne_zero n (actualReesChart_generator_ne_zero J t)
  let f : B →ₗ[B] P :=
    (LinearMap.toSpanSingleton B B c).codRestrict P fun x => by
      change x * c ∈ P
      rw [hP]
      exact Ideal.mem_span_singleton'.mpr ⟨x,rfl⟩
  have hi : Function.Injective f := by
    intro x y h
    exact mul_right_cancel₀ hc (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro y
    have hy : (y : B) ∈ Ideal.span (Set.singleton c) := hP ▸ y.property
    obtain ⟨x,hx⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨x,Subtype.ext hx⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi,hs⟩, fun _ => rfl⟩

/-- The opposite ideal-power generator is the left generator multiplied
by the n-th power of the existing native transition ratio. -/
theorem nativeExceptionalPower_overlap (s : actualReesIndex J) (n : ℕ) :
    cobleSecondNativeOverlapRight J t s ((algebraMap A (actualReesChart J s) s.val) ^ n) =
      reesOverlapLeftRing J t s ((algebraMap A (actualReesChart J t) t.val) ^ n) *
        (reesOverlapLeftRing J t s (reesChartRatio J t s)) ^ n := by
  let L := reesOverlapLeftRing J t s
  let R := cobleSecondNativeOverlapRight J t s
  let a := algebraMap A (actualReesChart J t) t.val
  let b := algebraMap A (actualReesChart J t) s.val
  let br := algebraMap A (actualReesChart J s) s.val
  let r := reesChartRatio J t s
  have hB : R br = L b := (DFunLike.congr_fun (nativeOverlapCoeff_comp J t s) s.val).symm
  have hR : a * r = b := cobleSecondNativeChart_ratio_relation J t s
  change R (br ^ n) = L (a ^ n) * (L r) ^ n
  calc
    _ = (R br) ^ n := map_pow R br n
    _ = (L b) ^ n := congrArg (fun s₁ : reesOverlap J t s => s₁ ^ n) hB
    _ = (L (a * r)) ^ n := congrArg (fun z : actualReesChart J t => (L z) ^ n) hR.symm
    _ = (L a * L r) ^ n :=
      congrArg (fun z : reesOverlap J t s => z ^ n) (map_mul L a r)
    _ = (L a) ^ n * (L r) ^ n := mul_pow (L a) (L r) n
    _ = _ := congrArg (fun z : reesOverlap J t s => z * (L r) ^ n) (map_pow L a n).symm

end EPIPaperI.CobleSecondBlowupChart
