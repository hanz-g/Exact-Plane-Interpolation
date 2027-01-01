import EPIPaperIRulingOverlap

/-! Test a family of labeled sections locally on the source, including nonreduced rings. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}} {J : U.IdealSheafData}
variable {I O L : J.blowup.IdealSheafData} {t : Tags K J n}
variable {b : X ⟶ U} {φ : X ⟶ SpecOf K} {f : Fin n → (X ⟶ J.blowup)}

theorem cover_inside {g : X ⟶ Y} {D : Y.IdealSheafData} (V : X.OpenCover)
    (h : ∀ i, D ≤ (V.f i ≫ g).ker) : D ≤ g.ker := by
  have e : (Scheme.Hom.ker (𝟙 X)).map g = g.ker := by rw [map_ker,Category.id_comp]
  rw [← e,le_map_iff_comap_le,← Scheme.Hom.iInf_ker_openCover_map_comp (𝟙 X) V]
  exact le_iInf fun i => by rw [Category.comp_id,← le_map_iff_comap_le,map_ker];exact h i

theorem lift_open {A : Type u} [CommRing A] [IsLocalRing A] (V : X.OpenCover)
    (y : SpecOf A ⟶ X) : ∃ i, ∃ x : SpecOf A ⟶ V.X i, x ≫ V.f i = y := by
  let a := y (IsLocalRing.closedPoint A)
  have h := local_range y (V.f (V.idx a)) (V.covers a)
  exact ⟨V.idx a,IsOpenImmersion.lift _ _ h,IsOpenImmersion.lift_fac _ _ _⟩

theorem Certified.of_cover (V : X.OpenCover)
    (h : ∀ i, Certified I t (V.f i ≫ b) (V.f i ≫ φ) (fun j => V.f i ≫ f j)) :
    Certified I t b φ f := by
  refine ⟨⟨fun j => V.hom_ext _ _ (fun i => ?_),fun j => cover_inside V (fun i =>
    (h i).inside j),?_⟩,?_⟩
  · rw [← Category.assoc]
    exact (h i).above j
  · intro R _ _ y z k m
    obtain ⟨i,x,rfl⟩ := lift_open V y
    rw [Category.assoc] at k
    simpa only [Category.assoc] using (h i).fibers x z k m
  intro y k j
  obtain ⟨i,x,rfl⟩ := lift_open V y
  rw [Category.assoc] at k
  simp only [Category.assoc]
  exact (h i).label x k j

end
end EPI.Incidence.Coble.RulingPoint
