import EPIPaperIScalarTraitReduction

/-! Compare two local generators by an isomorphism on a component. Only the value at the specified point is recorded. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u

open EPI.Incidence.Coble.Copies (SpecOf)
open Branch Lift
variable {K : Type u} [Field K]
    {X Y Z : Scheme.{u}} {M N F G : X.Modules} {U V : X.Opens}
    {q : Y ⟶ X} {p : SpecOf K ⟶ Y}
    {i : (pullback q).obj M ≅ (pullback q).obj N}
    {f : LineFrame M U} {g : LineFrame N U} {r : K}



def Along (q : Y ⟶ X) (p : SpecOf K ⟶ Y) (i : (pullback q).obj M ≅ (pullback q).obj N)
    (f : LineFrame M U) (g : LineFrame N U) (r : K) : Prop :=
  ∃ (h : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U)) (a : Γ(Y,q ⁻¹ᵁ U)),
    i.hom.app _ (q.pullbackSections M U f.section₀) =
      a • q.pullbackSections N U g.section₀ ∧ evalTrait p h a = r

theorem LineFrame.factor_unit {b c : LineFrame M U} (a : Γ(X,U))
    (e : b.section₀ = a • c.section₀) : IsUnit a := by
  have v : b.transition c (𝟙 U) a := by
    unfold LineFrame.transition LineFrame.restrict
    simpa using e
  exact v.invertible

theorem Along.ne_zero (h : Along q p i f g r) : r ≠ 0 := by
  obtain ⟨u,a,t,rfl⟩ := h
  have h := LineFrame.factor_unit (b:=(f.onPreimage q).via i) (c:=g.onPreimage q) a t
  exact (h.map (evalTrait p u)).ne_zero

private theorem backwards {R A B : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (e : A ≃ₗ[R] B) (v : Rˣ) (s : A) (t : B)
    (h : e s = v.val • t) : e.symm t = (v⁻¹).val • s := by
  apply e.injective
  rw [e.apply_symm_apply,_root_.map_smul,h,← mul_smul,Units.inv_mul,one_smul]

theorem Along.symm (h : Along q p i f g r) : Along q p i.symm g f r⁻¹ := by
  obtain ⟨u,a,e,rfl⟩ := h
  obtain ⟨v,rfl⟩ := LineFrame.factor_unit (b:=(f.onPreimage q).via i) (c:=g.onPreimage q) a e
  refine ⟨u,(v⁻¹).val,?_,?_⟩
  · let e' := ((sectionsFunctor (q ⁻¹ᵁ U)).mapIso i).toLinearEquiv
    exact backwards e' v (q.pullbackSections M U f.section₀) (q.pullbackSections N U g.section₀) e
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,Units.inv_mul,map_one]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
