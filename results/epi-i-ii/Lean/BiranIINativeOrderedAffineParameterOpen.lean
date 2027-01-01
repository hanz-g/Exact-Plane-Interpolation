import BiranIINativeFiniteOrderedParameterGeometry
import BiranIINativeOrderedSchemePower
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The actual ordered affine parameters are an actual open subscheme
of the ordered Cartesian power of the original surface over the
original ground. This compares literal projections, not just points. -/
namespace BiranII.NativeOrderedAffineParameterOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativeOrderedSchemePower BiranII.NativeAffineParameterSchemeProduct
open scoped AlgebraicGeometry
open BiranII.NativeFiniteOrderedParameterRing BiranII.NativeFiniteOrderedParameterGeometry
set_option autoImplicit false
noncomputable section
universe u

def orderedChartOpen {k : Type u} [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) {n : ℕ}
    (A : Fin n → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (v i)] :
    (orderedPower p n).Opens :=
  ⨅ i, orderedProjection p n i ⁻¹ᵁ (v i).opensRange

private theorem ordered_hom_ext {X S Z : Scheme.{u}} (p : X ⟶ S) (n : ℕ)
    (a b : Z ⟶ orderedPower p n)
    (hG : a ≫ orderedGround p n = b ≫ orderedGround p n)
    (hP : ∀ i, a ≫ orderedProjection p n i = b ≫ orderedProjection p n i) : a = b := by
  obtain ⟨_, _, hu⟩ := actual_orderedPower_product p n
    (b ≫ orderedGround p n) (fun i => b ≫ orderedProjection p n i) (by
      intro i
      rw [Category.assoc,orderedProjection_ground])
  exact (hu a ⟨hG,hP⟩).trans (hu b ⟨rfl,fun _ => rfl⟩).symm

private theorem parameter_hom_ext {k : Type u} [CommRing k] {n : ℕ}
    (A : Fin n → CommAlgCat.{u} k) {Z : Scheme.{u}}
    (a b : Z ⟶ orderedParameterScheme A)
    (hG : a ≫ orderedParameterGround A = b ≫ orderedParameterGround A)
    (hP : ∀ i, a ≫ orderedParameterProjection A i = b ≫ orderedParameterProjection A i) : a = b := by
  obtain ⟨_, _, hu⟩ := actual_ordered_parameter_scheme_product A
    (b ≫ orderedParameterGround A) (fun i => b ≫ orderedParameterProjection A i) (by
      intro i
      rw [Category.assoc, orderedParameterProjection_ground])
  exact (hu a ⟨hG,hP⟩).trans (hu b ⟨rfl,fun _ => rfl⟩).symm

theorem actual_ordered_affine_parameter_open_iso {k : Type u} [CommRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) {n : ℕ}
    (A : Fin n → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (A i)))) :
    ∃ e : orderedParameterScheme A ≅ (orderedChartOpen p A v).toScheme,
      (e.hom ≫ (orderedChartOpen p A v).ι) ≫ orderedGround p n = orderedParameterGround A ∧
      ∀ i, (e.hom ≫ (orderedChartOpen p A v).ι) ≫ orderedProjection p n i =
        orderedParameterProjection A i ≫ v i := by
  let U := orderedChartOpen p A v
  obtain ⟨f, hf, _⟩ := actual_orderedPower_product p n (orderedParameterGround A)
    (fun i => orderedParameterProjection A i ≫ v i) (by
      intro i
      rw [Category.assoc,hv i,orderedParameterProjection_ground])
  have hRange : Set.range f ⊆ Set.range U.ι := by
    rintro _ ⟨x,rfl⟩
    rw [Scheme.Opens.range_ι]
    change f x ∈ (↑(⨅ i, orderedProjection p n i ⁻¹ᵁ (v i).opensRange) : Set _)
    rw [Opens.coe_iInf]
    apply Set.mem_iInter.mpr
    intro i
    change orderedProjection p n i (f x) ∈ (v i).opensRange
    refine ⟨orderedParameterProjection A i x,?_⟩
    exact (congrArg (fun g : orderedParameterScheme A ⟶ X => g x) (hf.2 i)).symm
  let a : orderedParameterScheme A ⟶ U.toScheme := IsOpenImmersion.lift U.ι f hRange
  have ha : a ≫ U.ι = f := IsOpenImmersion.lift_fac U.ι f hRange
  have hsmall (i : Fin n) :
      Set.range (U.ι ≫ orderedProjection p n i) ⊆ Set.range (v i) := by
    rintro _ ⟨x,rfl⟩
    have hx : U.ι x ∈ U := x.property
    change U.ι x ∈ (↑(⨅ j, orderedProjection p n j ⁻¹ᵁ (v j).opensRange) : Set _) at hx
    rw [Opens.coe_iInf] at hx
    exact Set.mem_iInter.mp hx i
  let m (i : Fin n) : U.toScheme ⟶ Spec (CommRingCat.of (A i)) :=
    IsOpenImmersion.lift (v i) (U.ι ≫ orderedProjection p n i) (hsmall i)
  have hm (i : Fin n) : m i ≫ v i = U.ι ≫ orderedProjection p n i :=
    IsOpenImmersion.lift_fac (v i) _ (hsmall i)
  have hmg (i : Fin n) :
      m i ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A i))) =
        U.ι ≫ orderedGround p n := by
    rw [← hv i, ← Category.assoc, hm i,Category.assoc, orderedProjection_ground]
  obtain ⟨b, hb, _⟩ := actual_ordered_parameter_scheme_product A
    (U.ι ≫ orderedGround p n) m hmg
  have ham (i : Fin n) : a ≫ m i = orderedParameterProjection A i := by
    apply (cancel_mono (v i)).mp
    rw [Category.assoc, hm i, ← Category.assoc, ha, hf.2 i]
  have hab : a ≫ b = 𝟙 (orderedParameterScheme A) := by
    apply parameter_hom_ext A
    · rw [Category.assoc, hb.1, ← Category.assoc, ha, hf.1, Category.id_comp]
    · intro i
      rw [Category.assoc,hb.2 i,ham i,Category.id_comp]
  have hbf : b ≫ f = U.ι := by
    apply ordered_hom_ext p n
    · rw [Category.assoc,hf.1,hb.1]
    · intro i
      rw [Category.assoc,hf.2 i,← Category.assoc,hb.2 i,hm i]
  have hba : b ≫ a = 𝟙 U.toScheme := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc,ha,hbf,Category.id_comp]
  refine ⟨⟨a,b,hab,hba⟩,?_⟩
  change (a ≫ U.ι) ≫ orderedGround p n = orderedParameterGround A ∧
    ∀ i, (a ≫ U.ι) ≫ orderedProjection p n i = orderedParameterProjection A i ≫ v i
  rw [ha]
  exact hf

end
end BiranII.NativeOrderedAffineParameterOpen
