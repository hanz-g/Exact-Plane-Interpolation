import EPIPaperICommonNefSubtractPowers
import EPINativeCartierWeilNormalComparison
import EPINativeMovingCartierPrimeAvoidance
import BiranIINativePushforwardGlobalSectionsCokernel

/-! The actual positive signed line on the original locally factorial surface
has an effective Cartier/Weil representative. Remove exactly its genuine
greatest fixed Weil part using the already verified native fixed-removal and
Cartier comparison; the same moving line has identical native h⁰ and avoids
every actual codimension-one prime. This is the line-to-moving-divisor input,
not a new moving-part bound. -/
namespace BiranII.NativePositiveLineMovingDivisor
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open SchemeWeilDivisor TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open EPI.Incidence.Coble.GeometricNef
open EPI.NativeMovingDivisor EPI.NativeMovingCartierPrimeAvoidance
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Start with the actual given invertible sheaf, not a hypothetical effective
numerical class, and use the same effective representative for both the
native fixed-removal section equality and the absence of fixed primes. -/
theorem actual_native_positive_line_moving_divisor
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (L : InvertibleSheaf X)
    (hL : 0 < Module.finrank k Γ(L.obj,⊤)) :
    ∃ (D F : SchemeWeilDivisor X), 0 ≤ D ∧ 0 ≤ F ∧ F ≤ D ∧
      weilToLineBundleClassHom X D = Additive.ofMul (mk L) ∧
      (∀ g : Additive X.functionFieldˣ,
        0 ≤ D+(WeilDivisor.OrderSystem.ofScheme X).principalDivisor g →
        F ≤ D+(WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) ∧
      (∀ p : CodimensionOnePoint X, ∃ g : Additive X.functionFieldˣ,
        0 ≤ (D-F)+(WeilDivisor.OrderSystem.ofScheme X).principalDivisor g ∧
        ((D-F)+(WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) p=0) ∧
      (∀ p : CodimensionOnePoint X, ∃ s : Γ((actualMovingLine (D-F)).obj,⊤),
        (p : X) ∈ (actualMovingLine (D-F)).obj.nonvanishingLocus s) ∧
      Module.finrank k Γ((actualMovingLine (D-F)).obj,⊤) =
        Module.finrank k Γ(L.obj,⊤) := by
  classical
  let _ : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk (X := X)
  have hPos : 0 < betti k (mk L) 0 := by rw [betti_zero]; exact hL
  obtain ⟨I,hI,hClass⟩ := represented k hPos
  let T : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X := ofEffectiveCartier hI
  let D : SchemeWeilDivisor X := T.toWeilDivisor
  have hD : 0 ≤ D :=
    (isEffective_iff_toWeilDivisor_nonneg T).mp (isEffective_ofEffectiveCartier hI)
  have hDClass : weilToLineBundleClassHom X D = Additive.ofMul (mk L) := by
    change weilToLineBundleClassHom X T.toWeilDivisor = Additive.ofMul (mk L)
    rw [weilToLineBundleClassHom_toWeilDivisor]
    change Additive.ofMul (ofEffectiveCartier hI).toLineBundleClass = Additive.ofMul (mk L)
    rw [toLineBundleClass_ofEffectiveCartier,hClass,inv_inv]
  obtain ⟨F,hF,hFD,hBound,_hGreatest,hMove⟩ := actual_native_fixed_part D hD
  have hMovingClass (A : SchemeWeilDivisor X) :
      mk (actualMovingLine A) = (weilToLineBundleClassHom X A).toMul := by
    have h := weilToLineBundleClassHom_toWeilDivisor
      (equivCartierDivisorOfUniqueFactorizationMonoid A)
    rw [toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid] at h
    exact (congrArg Additive.toMul h).symm
  have hDLine : mk (actualMovingLine D) = mk L :=
    (hMovingClass D).trans (congrArg Additive.toMul hDClass)
  have hDZero : Module.finrank k Γ((actualMovingLine D).obj,⊤) =
      Module.finrank k Γ(L.obj,⊤) := by
    rw [← betti_zero k (actualMovingLine D),hDLine,betti_zero]
  obtain ⟨i,_hi,hBij⟩ := actual_native_cartier_remove_fixed_part_global_sections D F hF hBound
  let f := nativeActualGroundSectionsMap k i
  have hf : Function.Bijective f := hBij
  let e := LinearEquiv.ofBijective f hf
  have hZero : Module.finrank k Γ((actualMovingLine (D-F)).obj,⊤) =
      Module.finrank k Γ((actualMovingLine D).obj,⊤) := e.finrank_eq
  exact ⟨D,F,hD,hF,hFD,hDClass,hBound,hMove,
    actual_native_moving_line_no_fixed_codim_one (D-F) hMove,hZero.trans hDZero⟩

end
end BiranII.NativePositiveLineMovingDivisor
