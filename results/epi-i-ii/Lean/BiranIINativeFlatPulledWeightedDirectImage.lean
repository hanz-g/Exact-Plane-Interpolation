import BiranIINativeSelectedWeightedIdealDirectImage
import BiranIINativeFlatPulledReesCharts
import BiranIINativeFlatPulledWeightedIdeal
import BiranIINativeFlatPulledGraphRegularPair
/-! Actual weighted direct image on flat pullback of the SAME Rees
scheme and chosen graph ideal, using its true marked/off cover. Both
native ideal inclusions and canonical structure arrow retained. -/
namespace BiranII.NativeFlatPulledWeightedDirectImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.NativeFlatPulledAffineChart BiranII.NativeFlatPulledReesCharts
open BiranII.NativeFlatPulledWeightedIdeal BiranII.NativeFlatPulledGraphRegularPair
open BiranII.NativeSelectedWeightedIdealDirectImage BiranII.NativeSelectedVerticalStructure BiranII.NativeIdealDirectImage
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u w
theorem actual_native_flat_pulled_weighted_direct_image
    {T Y G : Scheme.{u}} {ν : Type w}
    (f : T ⟶ Y) [Flat f] [IsAffineHom f] (b : G ⟶ Y)
    (D K₀ : Y.IdealSheafData) (U : ν → Y.affineOpens)
    (W : Y.Opens) (hCover : W ⊔ (⨆ i, (U i).val) = ⊤)
    (l : ∀ i, Proj (grade (D.ideal (U i))) ⟶ G) (off : W.toScheme ⟶ G)
    (H : ∀ i, IsPullback (Proj.toSpecCoeff (grade (D.ideal (U i)))) (l i) (U i).property.fromSpec b)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b)
    (C : Type u) [CommRing C] (axis : ν → Fin 2 → C)
    (hGraphs : ∀ i, ∃ φ : MvPolynomial (Fin 2) C →+* Γ(Y,(U i).val),
      D.ideal (U i) = (RingHom.ker (MvPolynomial.eval (axis i))).map φ ∧ φ.Flat)
    (n : ν → ℕ)
    (hK : ∀ i, K₀.comap (U i).property.fromSpec =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (D.ideal (U i))))).ker ^ n i)
    (hKW : K₀.comap W.ι = ⊤) :
    let _F := pullback b f
    let p := pullback.snd b f
    let K := K₀.comap f
    let H' := K.comap p
    IsProper p ∧ IsIso (nativeStructureDirectImage p) ∧ H'.map p = K ∧
      ∃ e : (pushforward p).obj H'.sheaf ≅ K.sheaf,
        e.hom ≫ K.sheafι ≫ nativeStructureDirectImage p = (pushforward p).map H'.sheafι := by
  classical
  intro F p K H'
  let Q (i : ν) := nativeFlatPulledAffineChart f (U i)
  let B (i : ν) : CommRingCat.{u} := Γ(T,(Q i).V.val)
  let J (i : ν) : Ideal (B i) := (D.ideal (U i)).map (Q i).coeff.hom
  let j (i : ν) : Spec (B i) ⟶ T := (Q i).V.property.fromSpec
  let W' := f ⁻¹ᵁ W
  choose φ hJ hφ using hGraphs
  let x (i : ν) (a : Fin 2) : B i :=
    (Q i).coeff.hom (φ i (MvPolynomial.X a - MvPolynomial.C (axis i a)))
  have hReg (i : ν) : Ideal.span (Set.range (x i)) = J i ∧
      Ideal.span ({x i 0,x i 1} : Set (B i)) = J i ∧
      x i 0 ∈ (B i)⁰ ∧ x i 1 ∈ (B i)⁰ ∧
      Ideal.Quotient.mk (Ideal.span ({x i 0} : Set (B i))) (x i 1) ∈
        ((B i) ⧸ Ideal.span ({x i 0} : Set (B i)))⁰ :=
    actual_flat_pulled_graph_regular_pair (φ i) (hφ i) (Q i).coeff.hom (Q i).coeffFlat
      (axis i) (D.ideal (U i)) (hJ i)
  have hx (i : ν) (a : Fin 2) : x i a ∈ J i :=
    (hReg i).1 ▸ Ideal.subset_span ⟨a,rfl⟩
  have hOpenJ (i : ν) : IsOpenImmersion (j i) :=
    IsAffineOpen.isOpenImmersion_fromSpec (show IsAffineOpen (Q i).V.val from (Q i).V.property)
  have hChart (i : ν) : ∃ m : Proj (grade (J i)) ⟶ F,
      IsPullback (Proj.toSpecCoeff (grade (J i))) m (j i) p := by
    obtain ⟨m,_hm₁,_hm₂,Hm⟩ := actual_native_flat_pulled_rees_marked_chart f b D (U i) (Q i) (l i) (H i)
    exact ⟨m,Hm⟩
  choose m Hm using hChart
  have hmOpen (i : ν) : IsOpenImmersion (m i) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (Hm i) (hOpenJ i)
  have hRange (i : ν) : (j i).opensRange = f ⁻¹ᵁ (U i).val :=
    (TopologicalSpace.Opens.ext ((Scheme.Hom.coe_opensRange (j i)).trans (Q i).V.property.range_fromSpec)).trans
      (Q i).preimage_eq
  have hCov : W' ⊔ (⨆ i, (j i).opensRange) = ⊤ := by
    change f ⁻¹ᵁ W ⊔ (⨆ i, (j i).opensRange) = ⊤
    rw [show (fun i => (j i).opensRange) = (fun i => f ⁻¹ᵁ (U i).val) from funext hRange,
      ← Scheme.Hom.preimage_iSup,← Scheme.Hom.preimage_sup,hCover,Scheme.Hom.preimage_top]
  obtain ⟨off',_ho₁,ho₂,Ho⟩ := actual_native_pulled_rees_off_chart f b W off Hoff
  have hKoff : K.comap W'.ι = ⊤ := by
    change (K₀.comap f).comap W'.ι = ⊤
    rw [← comap_comp,(isPullback_morphismRestrict f W).flip.w,comap_comp,hKW,comap_top]
  have hHoff : H'.comap off' = ⊤ := by
    change (K.comap p).comap off' = ⊤
    rw [← comap_comp,ho₂]
    exact hKoff
  have hK' (i : ν) : K.comap (j i) =
      ofIdealTop (((J i) ^ n i).map (Scheme.ΓSpecIso (B i)).inv.hom) :=
    actual_native_flat_pulled_weighted_base_on_chart f D K₀ (U i) (Q i) (n i) (hK i)
  have hH (i : ν) : H'.comap (m i) = firstNativeExceptionalIdealSheaf (J i) ^ n i :=
    actual_native_weighted_base_chart_exceptional_power p K (J i) (j i) (n i) (m i) (Hm i) (hK' i)
  let _ : ∀ i, IsOpenImmersion (j i) := hOpenJ
  let _ : ∀ i, IsOpenImmersion (m i) := hmOpen
  exact actual_native_selected_weighted_ideal_direct_image p H' K W' off' Ho hHoff hKoff
    B J x hx (fun i => (hReg i).1) (fun i => (hReg i).2.1)
    (fun i => (hReg i).2.2.1) (fun i => (hReg i).2.2.2.1) (fun i => (hReg i).2.2.2.2)
    j m Hm hCov n hH hK'

end
end BiranII.NativeFlatPulledWeightedDirectImage
