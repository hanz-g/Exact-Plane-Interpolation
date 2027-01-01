import EPIDualNumberConormal

/-! Transfer the equation of the original divisor to any given
model of its ambient line bundle. The closed subscheme stays fixed. -/
namespace EPI.ActualNormalConnecting.Realized
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {Z : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k))]
  {L : Z.Modules} (C : Realized k L)

abbrev equationArrow : unitLine Z ⟶ L := L.unitHomEquivTop.symm C.section₀

theorem model_equation [IsIntegral Z] {M : Z.Modules} (e : L ≅ M) :
    ∃ w, (ShortComplex.mk (C.equationArrow ≫ e.hom)
      (nativePushPullLineUnit C.ideal.subschemeι M) w).ShortExact := by
  obtain ⟨z,hz⟩ := C.equation
  let j := C.ideal.subschemeι
  let p := nativePushPullLineUnit j L
  let q := nativePushPullLineUnit j M
  let l := (pullback j ⋙ pushforward j).mapIso e
  have r : e.hom ≫ q = p ≫ l.hom :=
    (pullbackPushforwardAdjunction j).unit.naturality e.hom
  have h : (C.equationArrow ≫ e.hom) ≫ q = 0 := by
    rw [Category.assoc,r,← Category.assoc,show C.equationArrow ≫ p = 0 from z,Limits.zero_comp]
  refine ⟨h,ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := ShortComplex.mk C.equationArrow p z)
      (S₂ := ShortComplex.mk (C.equationArrow ≫ e.hom) q h)
      (Iso.refl _) e l ?_ r) hz⟩
  exact Category.id_comp _

end
end EPI.ActualNormalConnecting.Realized
