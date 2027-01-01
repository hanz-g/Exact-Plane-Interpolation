import EPITowerSections

/-! The right arrow in a comparison of reduction rows is uniquely
determined on sections by the ambient line bundle map. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting Thickening
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (j : Z ⟶ Y)
  (M : InvertibleSheaf X) (N : InvertibleSheaf Y)

abbrev fibreMap (m : (pullback f).obj M.obj ⟶ N.obj) :=
  (pullbackComp j f).inv.app M.obj ≫ (pullback j).map m

variable [IsClosedImmersion (j ≫ f)] {ε : Γ(Y,⊤)}
  (T : Thickening ε (central j)) (hp : T.p = quotient j)
  (φ : (lineRow (j ≫ f) M).sc.map (pullback f) ⟶ (T.overLine N).sc)

theorem over_reduce (h : T.p = quotient j) : (T.overLine N).p = reduceLine j N := by
  change (ρ_ N.obj).inv ≫ (tensorLeft N.obj).map T.p = _
  rw [h]

include hp in
theorem read_projection :
    alongTower f j (restrictLine j N) (φ.τ₂ ≫ (T.overLine N).p) = fibreMap f j M N φ.τ₂ := by
  rw [along_post, over_reduce j N T hp]
  erw [restrict_reduce j N]
  unfold alongTower
  erw [Category.comp_id]
  rfl

include hp in
theorem read_right :
    alongTower f j (restrictLine j N) φ.τ₃ =
      restrictLine (j ≫ f) M ≫ fibreMap f j M N φ.τ₂ := by
  let D := lineRow (j ≫ f) M
  have he : Epi D.p := D.short.epi_g
  have h : (pullback f).map D.p ≫ φ.τ₃ = φ.τ₂ ≫ (T.overLine N).p := φ.comm₂₃.symm
  apply (cancel_epi ((pullback (j ≫ f)).map D.p)).mp
  rw [along_pre,h,read_projection f j M N T hp,← Category.assoc]
  change _ = ((pullback (j ≫ f)).map (reduceLine (j ≫ f) M) ≫ _) ≫ _
  rw [restrict_reduce,Category.id_comp]

include hp in
theorem under_right (a : unitLine Z ⟶ (pullback (j ≫ f)).obj M.obj) :
    (pullbackObjUnitIso f).inv ≫ (pullback f).map (under (j ≫ f) M a) ≫ φ.τ₃ =
      under j N (a ≫ fibreMap f j M N φ.τ₂) := by
  apply (readOn j N).injective
  rw [read_under,readOn_apply,section_tower,read_right f j M N T hp,
    ← Category.assoc _ (restrictLine (j ≫ f) M),← Category.assoc,← readOn_apply,read_under]

end
end EPI.ExtRow
