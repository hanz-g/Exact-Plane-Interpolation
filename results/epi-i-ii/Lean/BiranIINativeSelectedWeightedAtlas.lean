import BiranIINativeSelectedWeightedIdealDirectImage

/-! The literal geometric chart witness used for a single fixed
selected weighted ideal comparison. Keep the actual scheme, morphism,
source and target ideals as parameters; no replacement scheme. -/
namespace BiranII.NativeSelectedWeightedAtlas
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open BiranII.OriginalFirstNativeExceptionalIdealSheaf BiranII.NativeIdealDirectImage
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u v

structure WeightedAtlas {X Y : Scheme.{u}} (p : X ⟶ Y)
    (H : X.IdealSheafData) (K : Y.IdealSheafData) (ι : Type v) where
  W : Y.Opens
  off : W.toScheme ⟶ X
  offCart : IsPullback (𝟙 W.toScheme) off W.ι p
  offH : H.comap off = ⊤
  offK : K.comap W.ι = ⊤
  A : ι → CommRingCat.{u}
  J : ∀ i, Ideal (A i)
  x : ∀ i, Fin 2 → A i
  hx : ∀ i j, x i j ∈ J i
  hxJ : ∀ i, Ideal.span (Set.range (x i)) = J i
  hJ : ∀ i, Ideal.span ({x i 0,x i 1} : Set (A i)) = J i
  ha0 : ∀ i, x i 0 ∈ (A i)⁰
  hb0 : ∀ i, x i 1 ∈ (A i)⁰
  hbar : ∀ i, Ideal.Quotient.mk (Ideal.span ({x i 0} : Set (A i))) (x i 1) ∈
      ((A i) ⧸ Ideal.span ({x i 0} : Set (A i)))⁰
  u : ∀ i, Spec (A i) ⟶ Y
  hoU : ∀ i, IsOpenImmersion (u i)
  l : ∀ i, Proj (grade (J i)) ⟶ X
  hoL : ∀ i, IsOpenImmersion (l i)
  cart : ∀ i, IsPullback (Proj.toSpecCoeff (grade (J i))) (l i) (u i) p
  cov : W ⊔ (⨆ i, (u i).opensRange) = ⊤
  n : ι → ℕ
  hH : ∀ i, H.comap (l i) = firstNativeExceptionalIdealSheaf (J i) ^ n i
  hK : ∀ i, K.comap (u i) = ofIdealTop (((J i) ^ n i).map (Scheme.ΓSpecIso (A i)).inv.hom)

theorem actual_native_selected_weighted_direct_image_of_atlas
    {X Y : Scheme.{u}} (p : X ⟶ Y) (H : X.IdealSheafData) (K : Y.IdealSheafData)
    {ι : Type v} (D : WeightedAtlas p H K ι) :
    IsProper p ∧ IsIso (nativeStructureDirectImage p) ∧ H.map p = K ∧
      ∃ e : (pushforward p).obj H.sheaf ≅ K.sheaf,
        e.hom ≫ K.sheafι ≫ nativeStructureDirectImage p = (pushforward p).map H.sheafι := by
  let _ : ∀ i, IsOpenImmersion (D.u i) := D.hoU
  let _ : ∀ i, IsOpenImmersion (D.l i) := D.hoL
  exact BiranII.NativeSelectedWeightedIdealDirectImage.actual_native_selected_weighted_ideal_direct_image
    p H K D.W D.off D.offCart D.offH D.offK D.A D.J D.x D.hx D.hxJ D.hJ
    D.ha0 D.hb0 D.hbar D.u D.l D.cart D.cov D.n D.hH D.hK

end
end BiranII.NativeSelectedWeightedAtlas
