import EPI.SeamLineSchemeCompare

/-! Structure morphism to the ground field, and all affine tests over the field. -/
namespace EPI.Incidence.Coble.LineScheme
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
variable {B : Type u} [CommRing B] [Algebra K B]

def structureMap (K A : Type u) [Field K] [CommRing A] [Algebra K A] :
    affine A ⟶ affine K := Spec.map (CommRingCat.ofHom (algebraMap K A))

theorem over_field (φ : A →ₐ[K] B) :
    pull φ ≫ structureMap K A = structureMap K B := by
  rw [pull,structureMap,structureMap,← Spec.map_comp,← CommRingCat.ofHom_comp,
    show φ.toRingHom.comp (algebraMap K A) = algebraMap K B from RingHom.ext φ.commutes]

theorem over_bijective (d : affine B ⟶ affine A)
    (h : d ≫ structureMap K A = structureMap K B) :
    ∃! f : A →ₐ[K] B, pull f = d := by
  obtain ⟨q,rfl⟩ := Spec.map_surjective d
  rw [structureMap,structureMap,← Spec.map_comp] at h
  have t := Spec.map_injective h
  let f : A →ₐ[K] B := { q.hom with commutes' := fun a => congrArg (fun r => r.hom a) t }
  exact ⟨f,rfl,fun _ l => pull_injective l⟩

def base (K : Type u) [Field K] : LineScheme.line K ⟶ affine K :=
  pushout.desc (structureMap K (Polynomial K)) (structureMap K (Polynomial K))
    ((over_field (inc K)).trans (over_field (opposite K)).symm)

theorem chart_structure (K : Type u) [Field K] (i : Fin 2) :
    chart K i ≫ base K = structureMap K (Polynomial K) := by
  fin_cases i
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

theorem piece_structure (U : ParameterOpen.Window e F) (Q : NormalBase.Quartics (point e))
    (i : Fin 2) : pieceMap U Q i ≫ base K = structureMap K (Surface (U.piece Q i)) := by
  rw [pieceMap,Category.assoc,chart_structure,over_field]

end
end EPI.Incidence.Coble.LineScheme
