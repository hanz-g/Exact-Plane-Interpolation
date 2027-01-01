import EPI.SeamExceptionalLineCartier

/-! A blowup commutes with a possibly nonflat base map if the inverse image of the centre remains effective Cartier on the comparison fibre product. -/
namespace EPI.Incidence.Coble.BlowBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.PlaneBase
variable {X T Y B : Scheme.{u}} (I : X.IdealSheafData) (g : Y ⟶ X)
def CartierAfter : Prop :=
  ((I.comap g).comap (pullback.fst g I.blowupToBase)).IsEffectiveCartier

def returnMap (h : CartierAfter I g) :
    pullback g I.blowupToBase ⟶ (I.comap g).blowup :=
  (I.comap g).blowupLift _ h

@[reassoc]
theorem return_over (h : CartierAfter I g) :
    returnMap I g h ≫ (I.comap g).blowupToBase = pullback.fst g I.blowupToBase :=
  (I.comap g).blowupLift_blowupToBase _ _

theorem left (h : CartierAfter I g) :
    I.blowupBaseChangeHom g ≫ returnMap I g h = 𝟙 _ := by
  apply (I.comap g).blowup_hom_ext
  · rw [Category.assoc,return_over,blowupBaseChangeHom_fst,Category.id_comp]
  rw [Category.assoc,return_over,blowupBaseChangeHom_fst]
  exact (I.comap g).isEffectiveCartier_comap_blowupToBase

theorem right (h : CartierAfter I g) :
    returnMap I g h ≫ I.blowupBaseChangeHom g = 𝟙 _ := by
  apply I.pullback_blowupToBase_hom_ext g
  · rw [Category.assoc,blowupBaseChangeHom_fst,return_over,Category.id_comp]
  rw [Category.assoc,blowupBaseChangeHom_fst_assoc,return_over_assoc,comap_comp]
  exact h

theorem comparison (h : CartierAfter I g) : IsIso (I.blowupBaseChangeHom g) :=
  ⟨returnMap I g h,left I g h,right I g h⟩

end
end EPI.Incidence.Coble.BlowBase
