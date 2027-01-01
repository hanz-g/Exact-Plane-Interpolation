import EPIPaperIEulerCentral

/-! Identify the schematic central union with the literal closed fibre of the proper family. -/
namespace EPI.Incidence.Coble.CurveEuler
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
variable {X Y Z U : Scheme.{u}}
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.Thickness (baseMap SmoothingData)
open EPI.Incidence.Coble.Normal
variable {D B E C T : X.IdealSheafData}
variable {p : X ⟶ SpecOf (PowerSeries K)}

theorem central_square [X.Over (Spec (.of K))]
    (e : p ≫ fieldMap K = X ↘ Spec (.of K))
    (c : (Hypersurface.principal (PowerSeries.X : PowerSeries K)).comap p = T)
    (D : X.IdealSheafData) :
    IsPullback (inclusion (show D ≤ D ⊔ T from le_sup_left))
      ((D ⊔ T).subscheme ↘ Spec (.of K)) (baseMap D p) (ofRing PowerSeries.constantCoeff) := by
  let i := inclusion (show D ≤ D ⊔ T from le_sup_left)
  let f := ofRing (PowerSeries.constantCoeff (R:=K))
  have : IsClosedImmersion f :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have u : f.ker.comap (baseMap D p) = i.ker := by
    rw [baseMap,comap_comp,ModifiedCentre.special_kernel,c,
      ← comap_map_of_isClosedImmersion_comp i.ker D.subschemeι,map_ker,inclusion_subschemeι,
      ker_subschemeι,comap_sup]
    have w := D.subschemeι.comap_ker_self
    rw [ker_subschemeι] at w
    rw [w,bot_sup_eq]
  apply isPullback_of_isClosedImmersion _ _ _ _ _ u
  have l : f.ker ≤ (i ≫ baseMap D p).ker := by
    rw [← map_ker,← (map_gc _ _ _)]
    exact u.le
  let b := IsClosedImmersion.lift f _ l
  have w : b ≫ f = i ≫ baseMap D p := IsClosedImmersion.lift_fac _ _ l
  have z : b = (D ⊔ T).subscheme ↘ Spec (.of K) := by
    calc
      _ = (b ≫ f) ≫ fieldMap K := by rw [Category.assoc,closed_base,Category.comp_id]
      _ = _ := by
        rw [w,baseMap,← Category.assoc,inclusion_subschemeι,Category.assoc,e]
        rfl
  exact w.symm.trans (congrArg (· ≫ f) z)

end
end EPI.Incidence.Coble.CurveEuler
