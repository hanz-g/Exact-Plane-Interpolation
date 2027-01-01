import BiranIINativeFiniteOrderedParameterRing
import BiranIINativeAffineParameterSchemeProduct
import BiranIINativeParameterRosterReindex

/-! All ordered finite products are the actual native parameter spectrum
on the lifted Fin roster. The same original scheme projections and the
same original coproduct reindexing are read back through the literal
ULift equivalence. This is only a universe adapter. -/
namespace BiranII.NativeFiniteOrderedParameterGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeFiniteOrderedParameterRing BiranII.NativeAffineParameterSchemeProduct
open BiranII.NativeParameterRosterReindex BiranII.NativeAffineMarkParameterRing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [CommRing k] {n : ℕ}

abbrev orderedParameterScheme (A : Fin n → CommAlgCat.{u} k) : Scheme.{u} :=
  parameterScheme (orderedParameterFamily A)

abbrev orderedParameterGround (A : Fin n → CommAlgCat.{u} k) :
    orderedParameterScheme A ⟶ Spec (CommRingCat.of k) :=
  parameterGround (orderedParameterFamily A)

abbrev orderedParameterProjection (A : Fin n → CommAlgCat.{u} k) (i : Fin n) :
    orderedParameterScheme A ⟶ Spec (CommRingCat.of (A i)) :=
  parameterProjection (orderedParameterFamily A) ⟨i⟩

theorem orderedParameterProjection_ground (A : Fin n → CommAlgCat.{u} k) (i : Fin n) :
    orderedParameterProjection A i ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A i))) =
      orderedParameterGround A :=
  parameterProjection_ground (orderedParameterFamily A) ⟨i⟩

theorem actual_ordered_parameter_scheme_product
    (A : Fin n → CommAlgCat.{u} k) {Z : Scheme.{u}}
    (π : Z ⟶ Spec (CommRingCat.of k))
    (m : ∀ i, Z ⟶ Spec (CommRingCat.of (A i)))
    (hm : ∀ i, m i ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A i))) = π) :
    ∃! f : Z ⟶ orderedParameterScheme A, f ≫ orderedParameterGround A = π ∧
      ∀ i, f ≫ orderedParameterProjection A i = m i := by
  obtain ⟨f,hf,hu⟩ := actual_original_parameter_scheme_product
    (orderedParameterFamily A) π (fun i => m i.down) (fun i => hm i.down)
  refine ⟨f,⟨hf.1,fun i => hf.2 ⟨i⟩⟩,?_⟩
  intro g hg
  apply hu g
  refine ⟨hg.1,?_⟩
  intro i
  rcases i with ⟨i⟩
  exact hg.2 i

abbrev orderedParameterRosterEquiv {I : Type u} (e : Fin n ≃ I) :
    ULift.{u} (Fin n) ≃ I :=
  (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).trans e

abbrev orderedParameterReindex {I : Type u} (A : I → CommAlgCat.{u} k) (e : Fin n ≃ I) :
    orderedParameterRing (A ∘ e) ≃ₐ[k] parameterRing A :=
  parameterReindex A (orderedParameterRosterEquiv e)

theorem actual_ordered_parameterPoint_reindex {F : Type u} [CommRing F] [Algebra k F]
    {I : Type u} (A : I → CommAlgCat.{u} k) (e : Fin n ≃ I)
    (q : ∀ i, A i →ₐ[k] F) (d : orderedParameterRing (A ∘ e)) :
    parameterPoint A q (orderedParameterReindex A e d) =
      orderedParameterPoint (A ∘ e) (fun i => q (e i)) d :=
  actual_parameterPoint_reindex A (orderedParameterRosterEquiv e) q d

theorem actual_ordered_parameterPoint_original_roster
    {F : Type u} [CommRing F] [Algebra k F] {I : Type u}
    (A : I → CommAlgCat.{u} k) (e : Fin n ≃ I)
    (q : ∀ i, (A ∘ e) i →ₐ[k] F) (δ : parameterRing A) :
    ∃ Q : ∀ i, A i →ₐ[k] F,
      (∀ i, Q (e i) = q i) ∧
      parameterPoint A Q δ =
        orderedParameterPoint (A ∘ e) q ((orderedParameterReindex A e).symm δ) := by
  obtain ⟨Q,hQ,hδ⟩ := actual_parameterPoint_original_roster A
    (orderedParameterRosterEquiv e) (fun i => q i.down) δ
  exact ⟨Q,fun i => hQ ⟨i⟩,hδ⟩
end
end BiranII.NativeFiniteOrderedParameterGeometry
