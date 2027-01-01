import EPIPaperICommonApplicationSingleZeroSection

/-! A point whose cut contains the pullback of a section divisor lies on that very section, over an arbitrary test scheme. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing
variable {X Y S B : Scheme.{u}}

theorem mark_over_section {π : Y ⟶ B} [IsSeparated π]
    {Q : B ⟶ Y} (t : Q ≫ π = 𝟙 _)
    {I : Y.IdealSheafData} (k : Q.ker = I)
    {q : X ⟶ Y} {f : X ⟶ S} {g : S ⟶ B}
    (h : q ≫ π = f ≫ g)
    {r : S ⟶ X} (b : r ≫ f = 𝟙 _) (a : I.comap q ≤ r.ker) :
    r ≫ q = g ≫ Q := by
  have : IsClosedImmersion Q := Q.isClosedImmersion_of_comp_eq_id t
  have d : Q.ker ≤ (r ≫ q).ker := by
    rw [k,Scheme.Hom.ker_comp,le_map_iff_comap_le]
    exact a
  let l := IsClosedImmersion.lift Q (r ≫ q) d
  have fac : l ≫ Q = r ≫ q := IsClosedImmersion.lift_fac _ _ _
  have e : l = g := by
    calc
      l = l ≫ (𝟙 _) := (Category.comp_id _).symm
      _ = g := by rw [← t,← Category.assoc,fac,Category.assoc,h,← Category.assoc,b,Category.id_comp]
  rw [← fac,e]

end
end EPI.Incidence.Coble.TwoWeights.Applications
