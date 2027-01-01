import BiranIINativePullbackTopUnitNaturality

/-! Rigid comparison of the two actual paths from an attaching
scheme to its labelled plane. The isomorphism is the literal native
pullback composition and congruence, with its full section readback. -/
namespace BiranII.NativePullbackThreeToTwoTop
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections
open BiranII.NativePullbackTopUnitNaturality
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {Z X Y P Q : Scheme.{u}}

def nativePullbackThreeToTwoIso
    (i : Z ⟶ X) (p : X ⟶ Y) (w : Y ⟶ P) (r : Z ⟶ Q) (j : Q ⟶ P)
    (h : r ≫ j = (i ≫ p) ≫ w) (T : P.Modules) :
    (pullback i).obj ((pullback p).obj ((pullback w).obj T)) ≅
      (pullback r).obj ((pullback j).obj T) :=
  (pullbackComp i p).app ((pullback w).obj T) ≪≫
    (pullbackComp (i ≫ p) w).app T ≪≫
    (pullbackCongr h.symm).app T ≪≫ ((pullbackComp r j).app T).symm

theorem actual_native_pullback_three_to_two_top
    (i : Z ⟶ X) (p : X ⟶ Y) (w : Y ⟶ P) (r : Z ⟶ Q) (j : Q ⟶ P)
    (h : r ≫ j = (i ≫ p) ≫ w) (T : P.Modules) (s : Γ(T,⊤)) :
    (nativePullbackThreeToTwoIso i p w r j h T).hom.app ⊤
      (actualNativePullSection i ((pullback p).obj ((pullback w).obj T)) ⊤
        (actualNativePullSection p ((pullback w).obj T) ⊤ (actualNativePullSection w T ⊤ s))) =
      actualNativePullSection r ((pullback j).obj T) ⊤
        (actualNativePullSection j T ⊤ s) := by
  let T₀ := (pullback w).obj T
  let t := actualNativePullSection w T ⊤ s
  let e₁ := (pullbackComp i p).app T₀
  let e₂ := (pullbackComp (i ≫ p) w).app T
  let e₃ := (pullbackCongr h.symm).app T
  let e₄ := ((pullbackComp r j).app T).symm
  have h₁ : e₁.hom.app ⊤
      (actualNativePullSection i ((pullback p).obj T₀) ⊤ (actualNativePullSection p T₀ ⊤ t)) =
      actualNativePullSection (i ≫ p) T₀ ⊤ t :=
    actual_native_pullback_top_unit_comp p i T₀ t
  have h₂ : e₂.hom.app ⊤ (actualNativePullSection (i ≫ p) T₀ ⊤ t) =
      actualNativePullSection ((i ≫ p) ≫ w) T ⊤ s :=
    actual_native_pullback_top_unit_comp w (i ≫ p) T s
  have h₃ : e₃.hom.app ⊤ (actualNativePullSection ((i ≫ p) ≫ w) T ⊤ s) =
      actualNativePullSection (r ≫ j) T ⊤ s :=
    actual_native_pullback_top_unit_congr h.symm T s
  have h₄ : e₄.hom.app ⊤ (actualNativePullSection (r ≫ j) T ⊤ s) =
      actualNativePullSection r ((pullback j).obj T) ⊤ (actualNativePullSection j T ⊤ s) :=
    actualNativePullSection_comp j r T ⊤ s
  change e₄.hom.app ⊤ (e₃.hom.app ⊤ (e₂.hom.app ⊤ (e₁.hom.app ⊤
    (actualNativePullSection i ((pullback p).obj T₀) ⊤ (actualNativePullSection p T₀ ⊤ t))))) = _
  rw [h₁,h₂,h₃,h₄]

end
end BiranII.NativePullbackThreeToTwoTop
