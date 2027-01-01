import BiranIINativeSelectedReesPrincipalChart
import BiranIINativeFlatRegularPair
import BiranIISecondGraphNativeStructureSections
import BiranIINativeStructureAppCartesianOpen

/-! Actual principal structure-section map on the original selected
marked chart. The native localized two graph pivots are still a regular
pair, and the actual Cartesian open chart transfers their top coefficient
bijection to the original p.app on its literal range. -/
namespace BiranII.NativeSelectedReesPrincipalStructure
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u

open BiranII.NativeSelectedReesPrincipalChart BiranII.NativeFlatRegularPair
open BiranII.NativeStructureAppCartesianOpen BiranII.SecondGraphNativeStructureSections
open BiranII.NativeFlatReesCanonicalProjection

theorem actual_native_selected_rees_principal_structure
    {X Y : Scheme.{u}} (p : X ⟶ Y) {A : Type u} [CommRing A]
    (J : Ideal A) {a b : A} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set A) = J) (ha0 : a ∈ A⁰) (hb0 : b ∈ A⁰)
    (hbar : Ideal.Quotient.mk (Ideal.span ({a} : Set A)) b ∈
      (A ⧸ Ideal.span ({a} : Set A))⁰)
    (u : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion u]
    (l : Proj (grade J) ⟶ X) [IsOpenImmersion l]
    (H : IsPullback (Proj.toSpecCoeff (grade J)) l u p) (g : A) :
    IsIso (p.app (u ''ᵁ PrimeSpectrum.basicOpen g)) := by
  let B := Localization.Away g
  let f₀ : A →+* B := algebraMap A B
  let _ : Module.Flat A B := by infer_instance
  let JB := J.map f₀
  let q : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom f₀)
  let f : Proj (grade JB) ⟶ Proj (grade J) :=
    Proj.map (nativeFlatReesScalarGradedMap (S := B) J)
      (nativeFlatReesScalarGradedIrrelevant (S := B) J)
  let v := q ≫ u
  let j := f ≫ l
  let D := u ''ᵁ PrimeSpectrum.basicOpen g
  obtain ⟨_hAff,hChart,hOpen,_hR⟩ := actual_native_selected_rees_principal_chart p J u l H g
  let _ : IsOpenImmersion q := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))))
    infer_instance
  let _ : IsOpenImmersion v := inferInstance
  let _ : IsOpenImmersion j := hOpen
  have hv : v.opensRange = D := by
    change (q ≫ u).opensRange = _
    rw [Scheme.Hom.opensRange_comp]
    have hq : q.opensRange = (PrimeSpectrum.basicOpen g : (Spec (CommRingCat.of A)).Opens) :=
      Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) g
    exact congrArg (fun O : (Spec (CommRingCat.of A)).Opens => u ''ᵁ O) hq
  obtain ⟨ha',hb',hbar'⟩ := actual_native_flat_mapped_regular_pair (B := B) a b ha0 hb0 hbar
  have hJB : Ideal.span ({f₀ a,f₀ b} : Set B) = JB := by
    change _ = J.map f₀
    rw [← hJ,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  have hTop : IsIso (Proj.toSpecCoeff (grade JB)).appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (actual_native_graph_structure_global_sections JB
        (Ideal.mem_map_of_mem f₀ ha) (Ideal.mem_map_of_mem f₀ hb) hJB ha' hb' hbar')
  exact actual_structure_app_of_native_open_chart p (Proj.toSpecCoeff (grade JB)) v j hChart D hv hTop

end
end BiranII.NativeSelectedReesPrincipalStructure
