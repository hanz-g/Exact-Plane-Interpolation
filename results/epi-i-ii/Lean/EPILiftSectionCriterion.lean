import EPIEmbeddedObstructionIso

/-! The zero obstruction is equivalent to lifting the original section,
with literal equality of sections on the central fibre. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} {A Q : X.Modules}

theorem boundary_vanish (D : ExtRow A Q) (a : unitLine X ⟶ Q) :
    cohomologyδ D.short 0 1 rfl (element a) = 0 ↔
      ∃ t : Γ(D.E,⊤), (D.E.unitHomEquivTop.symm t : unitLine X ⟶ D.E) ≫ D.p = a := by
  rw [exact_cohomologyMap_cohomologyδ D.short 0 1 rfl]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨f,rfl⟩ := (element_bijective _).surjective b
    refine ⟨D.E.unitHomEquivTop f,?_⟩
    refine (congrArg (fun f' : unitLine X ⟶ D.E => f' ≫ D.p)
      (D.E.unitHomEquivTop.symm_apply_apply f)).trans ?_
    exact (element_bijective Q).injective ((map_element f D.p).symm.trans h)
  · rintro ⟨t,h⟩
    exact ⟨element (D.E.unitHomEquivTop.symm t),
      (map_element _ D.p).trans (congrArg element h)⟩

theorem lift_to_fibre (i : Y ⟶ X) (M : X.Modules) (v : Γ(M,⊤))
    (s : Γ((pullback i).obj M,⊤)) :
    (M.unitHomEquivTop.symm v : unitLine X ⟶ M) ≫ nativePushPullLineUnit i M =
        Thickening.quotient i ≫ (pushforward i).map
          (((pullback i).obj M).unitHomEquivTop.symm s : unitLine Y ⟶ (pullback i).obj M) ↔
      i.pullbackSections M ⊤ v = s := by
  let a : unitLine X ⟶ M := M.unitHomEquivTop.symm v
  let b : unitLine Y ⟶ (pullback i).obj M := ((pullback i).obj M).unitHomEquivTop.symm s
  let H := pullbackPushforwardAdjunction i
  let u := pullbackObjUnitIso i
  have l : H.homEquiv _ _ ((pullback i).map a) = a ≫ nativePushPullLineUnit i M :=
    (H.unit.naturality a).symm
  have r : H.homEquiv _ _ (u.hom ≫ b) = Thickening.quotient i ≫ (pushforward i).map b := by
    rw [Adjunction.homEquiv_naturality_right]
    exact congrArg (· ≫ (pushforward i).map b)
      ((pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom i).trans (pushforward_ε i).symm)
  change a ≫ _ = _ ≫ (pushforward i).map b ↔ _
  rw [← l,← r]
  refine (H.homEquiv (unitLine X) ((pullback i).obj M)).injective.eq_iff.trans ?_
  refine (u.inv_comp_eq (f := (pullback i).map a) (g := b)).symm.trans ?_
  exact (congrArg (· = b) (unitHomEquivTop_symm_pullbackSections i M v).symm).to_iff.trans
    ((pullback i).obj M).unitHomEquivTop.symm.injective.eq_iff

end
end EPI.ExtRow
