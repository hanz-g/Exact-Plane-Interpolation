import BiranIINativeBaseWeightedIdealMap

/-! Read actual weighted marked ideal along the same two coefficient
cut maps, and identify the horizontal total ideal with pullback of
that weighted base ideal. The two squares are literal equalities of
scheme arrows, not equivalences of points or arbitrary module isos. -/
namespace BiranII.NativeBaseWeightedIdealTwoCuts
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open BiranII.NativeBaseWeightedIdealMap
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_base_weighted_ideal_two_cut_affine
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (J : Ideal A) (n : ℕ)
    {X Y Z : Scheme.{u}} (K : X.IdealSheafData)
    (inc : Spec (CommRingCat.of A) ⟶ X) (e₀ : Y ⟶ X) (e : Z ⟶ Y)
    (j : Spec (CommRingCat.of C) ⟶ Z)
    (h : j ≫ e ≫ e₀ = Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) ≫ inc)
    (hK : K.comap inc = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker ^ n) :
    ((K.comap e₀).comap e).comap j =
      ofIdealTop ((((J.map f).map g) ^ n).map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom) := by
  let F := CommRingCat.ofHom f
  let G := CommRingCat.ofHom g
  have hc : Spec.map (CommRingCat.ofHom (g.comp f)) = Spec.map G ≫ Spec.map F :=
    Spec.map_comp F G
  have h' : j ≫ e ≫ e₀ = Spec.map (CommRingCat.ofHom (g.comp f)) ≫ inc := by
    rw [h,hc,Category.assoc]
  calc
    ((K.comap e₀).comap e).comap j = K.comap (j ≫ e ≫ e₀) := by rw [comap_comp,comap_comp]
    _ = K.comap (Spec.map (CommRingCat.ofHom (g.comp f)) ≫ inc) :=
      congrArg (fun l => K.comap l) h'
    _ = (K.comap inc).comap (Spec.map (CommRingCat.ofHom (g.comp f))) := comap_comp _ _ _
    _ = _ := by
      rw [hK,Ideal.map_map]
      exact actual_native_affine_ideal_power_coeff_map (g.comp f) J n

theorem actual_native_weighted_total_pullback_two_squares
    {X Y X₀ Y₀ X₁ Y₁ : Scheme.{u}}
    (p : X ⟶ Y) (e₀ : Y₀ ⟶ Y) (b₀ : X₀ ⟶ X)
    (p₀ : X₀ ⟶ Y₀) (e₁ : Y₁ ⟶ Y₀) (b₁ : X₁ ⟶ X₀) (p₁ : X₁ ⟶ Y₁)
    (h₀ : b₀ ≫ p = p₀ ≫ e₀) (h₁ : b₁ ≫ p₀ = p₁ ≫ e₁)
    {ι : Type v} (J : ι → Y.IdealSheafData) (s : Finset ι) (w : ι → ℕ) :
    let K : Y.IdealSheafData := ∏ i ∈ s, J i ^ w i
    let H : X.IdealSheafData := ∏ i ∈ s, (J i).comap p ^ w i
    (H.comap b₀).comap b₁ = ((K.comap e₀).comap e₁).comap p₁ := by
  intro K H
  have hH : H = K.comap p := by
    change (∏ i ∈ s, (J i).comap p ^ w i) = (∏ i ∈ s, J i ^ w i).comap p
    rw [comap_prod]
    simp only [comap_pow]
  have h0 : H.comap b₀ = (K.comap e₀).comap p₀ := by
    rw [hH,← comap_comp,h₀,comap_comp]
  rw [h0,← comap_comp,h₁,comap_comp]

theorem actual_native_ideal_unit_on_exact_complement
    {X : Scheme.{u}} (I : X.IdealSheafData) (W : X.Opens)
    (hW : W = I.support.compl) : I.comap W.ι = ⊤ := by
  apply (comap_eq_top_iff I W.ι).mpr
  rw [← hW,Scheme.Opens.ι_preimage_self]

end
end BiranII.NativeBaseWeightedIdealTwoCuts
