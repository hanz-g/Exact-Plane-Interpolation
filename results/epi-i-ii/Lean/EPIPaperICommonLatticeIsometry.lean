import EPIPaperICommonLatticePairing

/-! The marked lattice embeds in the Picard group. Read every coordinate by pairing and distinguish the signed lift from the old truncation. -/
namespace EPI.Incidence.Coble.TwoWeights.Lattice
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal Cusp
variable {A B D : Div}

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
open BlowBase
open EPI.Incidence.Coble.SectionCurve (total Oplus strictClass)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_toInvertibleSheaf_mul)
open TauCeti.AlgebraicGeometry.Chow
attribute [local instance] MvPolynomial.gradedAlgebra

theorem signed_injective : Function.Injective (signed i) := by
  intro A B e
  have k (T : Div) : pair A T = pair B T := by
    rw [← signed_intersection i A,← signed_intersection i B,e]
  apply Prod.ext
  · simpa [pair,plane] using k (plane 1)
  · exact funext fun j => by
      simpa only [exceptional_pair] using k (exceptional j)

theorem signed_sub (A B : Div) : signed i (A-B) = signed i A / signed i B := by
  rw [sub_eq_add_neg,signed_add,signed_neg,div_eq_mul_inv]

theorem signed_scale (a : ℤ) (D : Div) : signed i (a • D) = signed i D ^ a := by
  let m : Multiplicative Div →* LineBundleClass (general v) :=
    MonoidHom.mk' (fun x => signed i x.toAdd) (fun x y => signed_add i _ _)
  exact map_zpow m (Multiplicative.ofAdd D) a

theorem strict_positive (D : Div) : strictClass i D = signed i D⁺ := by
  rw [signed_of_nonneg i (positive D)]
  have u : D.1.toNat = D⁺.1.toNat := by
    change D.1.toNat = (max D.1 0).toNat
    omega
  have w : ordersOf D = ordersOf D⁺ := by
    funext k
    change (D.2 k).toNat = (max (D.2 k) 0).toNat
    omega
  exact congrArg₂ (fun (n : ℕ) (m : Ten → ℕ) =>
    mk (total v n) * mk (ExceptionalWeight.cartier
      (show Separated (coordsOf v) from separate i) m).toInvertibleSheaf) u w

theorem strict_agrees_iff (D : Div) : strictClass i D = signed i D ↔ Nonnegative D := by
  refine ⟨fun h => ?_,fun p => (signed_of_nonneg i p).symm⟩
  rw [strict_positive] at h
  exact (signed_injective i h) ▸ positive D

end
end EPI.Incidence.Coble.TwoWeights.Lattice
