import BiranIINativeFlatPulledReesCharts
import BiranIISelectedNativeVerticalIntegralCover

/-! Integrality of the literal flat pullback of the original
affine-glued Rees scheme.  The proof applies the already verified
native Rees cover integrality detector to the pulled marked
charts with their actual mapped ideals, and actual complement.
Only the actual integral base and its nonempty off-support open
are required; no arbitrary component-integrality assumptions. -/
namespace BiranII.NativeFlatPulledReesIntegral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open BiranII.NativeFlatPulledAffineChart BiranII.NativeFlatPulledReesCharts
open BiranII.SelectedNativeVerticalIntegralCover
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_flat_pulled_rees_integral
    {T Y G : Scheme.{u}} [IsIntegral T] {ν : Type w}
    (f : T ⟶ Y) [Flat f] [IsAffineHom f] (b : G ⟶ Y)
    (D : Y.IdealSheafData) (U : ν → Y.affineOpens)
    (W : Y.Opens) (hW : W = D.support.compl)
    (hCover : W ⊔ (⨆ i, (U i).val) = ⊤)
    (l : ∀ i, Proj (grade (D.ideal (U i))) ⟶ G) (off : W.toScheme ⟶ G)
    (H : ∀ i, IsPullback (Proj.toSpecCoeff (grade (D.ideal (U i)))) (l i)
      (U i).property.fromSpec b)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b)
    (hNonempty : ((D.comap f).support.compl : Set ↥T).Nonempty) :
    IsIntegral (pullback b f) := by
  let F := pullback b f
  let p : F ⟶ T := pullback.snd b f
  let J := D.comap f
  let Q (i : ν) := nativeFlatPulledAffineChart f (U i)
  let V (i : ν) : T.Opens := (Q i).V.val
  let W' := f ⁻¹ᵁ W
  let B (i : ν) : CommRingCat.{u} := Γ(T,V i)
  let K (i : ν) : Ideal (B i) := (D.ideal (U i)).map (Q i).coeff.hom
  let j (i : ν) : Spec (B i) ⟶ T := (Q i).V.property.fromSpec
  have hjOpen (i : ν) : IsOpenImmersion (j i) :=
    IsAffineOpen.isOpenImmersion_fromSpec (show IsAffineOpen (V i) from (Q i).V.property)
  have hjRange (i : ν) : Set.range (j i) = (V i : Set ↥T) :=
    (Q i).V.property.range_fromSpec
  have hI (i : ν) : J.comap (j i) = Scheme.IdealSheafData.ofIdealTop
      ((K i).map (Scheme.ΓSpecIso (B i)).inv.hom) :=
    actual_native_flat_pulled_affine_ideal f D (U i) (Q i)
  have hChart (i : ν) : ∃ m : Proj (grade (K i)) ⟶ F,
      IsPullback (Proj.toSpecCoeff (grade (K i))) m (j i) p := by
    obtain ⟨m,_h₁,_h₂,Hm⟩ :=
      actual_native_flat_pulled_rees_marked_chart f b D (U i) (Q i) (l i) (H i)
    exact ⟨m,Hm⟩
  choose m Hm using hChart
  obtain ⟨off',_h₁,_h₂,Hoff'⟩ := actual_native_pulled_rees_off_chart f b W off Hoff
  have hW' : W' = J.support.compl := by
    change f ⁻¹ᵁ W = (D.comap f).support.compl
    rw [hW,Scheme.IdealSheafData.support_comap]
    rfl
  have hNe : Nonempty W'.toScheme := by
    obtain ⟨x,hx⟩ := hNonempty
    exact ⟨⟨x,hW'.symm ▸ hx⟩⟩
  have hV : (fun i => V i) = (fun i => f ⁻¹ᵁ (U i).val) :=
    funext (fun i => (Q i).preimage_eq)
  have hCover' : W' ⊔ (⨆ i, V i) = ⊤ := by
    change f ⁻¹ᵁ W ⊔ (⨆ i, V i) = ⊤
    rw [hV,← Scheme.Hom.preimage_iSup,← Scheme.Hom.preimage_sup,hCover,Scheme.Hom.preimage_top]
  exact actual_selected_vertical_is_integral_by_its_native_rees_cover
    p J V W' hW' hNe hCover' B K j hjOpen hjRange m off' Hm Hoff' hI

end
end BiranII.NativeFlatPulledReesIntegral
