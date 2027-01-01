import BiranIINativeSelectedWeightedIdealContraction
import BiranIINativeSelectedVerticalStructure
import BiranIINativeSelectedVerticalProper

/-! The already checked geometric and algebraic providers on a literal
marked native Rees cover yield actual properness, canonical structure
direct-image isomorphism, weighted ideal contraction and its compatible
native module isomorphism. No choice of a different projection or ideal. -/
namespace BiranII.NativeSelectedWeightedIdealDirectImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.NativeIdealDirectImage BiranII.NativeSelectedVerticalStructure
open BiranII.NativeSelectedVerticalProper BiranII.NativeSelectedWeightedIdealContraction
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_selected_weighted_ideal_direct_image
    {X Y : Scheme.{u}} (p : X ⟶ Y) (H : X.IdealSheafData) (K : Y.IdealSheafData)
    (W : Y.Opens) (off : W.toScheme ⟶ X) (HO : IsPullback (𝟙 W.toScheme) off W.ι p)
    (hHW : H.comap off = ⊤) (hKW : K.comap W.ι = ⊤)
    {ι : Type v} (A : ι → CommRingCat.{u}) (J : ∀ i, Ideal (A i))
    (x : ∀ i, Fin 2 → A i) (hx : ∀ i j, x i j ∈ J i)
    (hxJ : ∀ i, Ideal.span (Set.range (x i)) = J i)
    (hJ : ∀ i, Ideal.span ({x i 0,x i 1} : Set (A i)) = J i)
    (ha0 : ∀ i, x i 0 ∈ (A i)⁰) (hb0 : ∀ i, x i 1 ∈ (A i)⁰)
    (hbar : ∀ i, Ideal.Quotient.mk (Ideal.span ({x i 0} : Set (A i))) (x i 1) ∈
      ((A i) ⧸ Ideal.span ({x i 0} : Set (A i)))⁰)
    (u : ∀ i, Spec (A i) ⟶ Y) [∀ i, IsOpenImmersion (u i)]
    (l : ∀ i, Proj (grade (J i)) ⟶ X) [∀ i, IsOpenImmersion (l i)]
    (HC : ∀ i, IsPullback (Proj.toSpecCoeff (grade (J i))) (l i) (u i) p)
    (hCov : W ⊔ (⨆ i, (u i).opensRange) = ⊤)
    (n : ι → ℕ)
    (hH : ∀ i, H.comap (l i) = firstNativeExceptionalIdealSheaf (J i) ^ n i)
    (hK : ∀ i, K.comap (u i) = ofIdealTop (((J i) ^ n i).map (Scheme.ΓSpecIso (A i)).inv.hom)) :
    IsProper p ∧ IsIso (nativeStructureDirectImage p) ∧ H.map p = K ∧
      ∃ e : (pushforward p).obj H.sheaf ≅ K.sheaf,
        e.hom ≫ K.sheafι ≫ nativeStructureDirectImage p = (pushforward p).map H.sheafι := by
  have hp : IsProper p := actual_native_selected_vertical_proper p W off HO A J x hxJ u l HC hCov
  let _ : IsProper p := hp
  let _ : QuasiCompact p := inferInstance
  have hη : IsIso (nativeStructureDirectImage p) :=
    actual_native_selected_vertical_structure p W off HO A J (fun i => x i 0) (fun i => x i 1)
      (fun i => hx i 0) (fun i => hx i 1) hJ ha0 hb0 hbar u l HC hCov
  have hMap : H.map p = K := actual_selected_weighted_ideal_contraction p H K W off HO hHW hKW
    A J x hx hxJ hJ ha0 hb0 hbar u l HC hCov n hH hK
  refine ⟨hp,hη,hMap,?_⟩
  rw [← hMap]
  exact actual_native_ideal_direct_image_over_structure p H hη

end
end BiranII.NativeSelectedWeightedIdealDirectImage
