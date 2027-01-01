import EPIPaperIEulerSmoothing

/-! Identify the strict transform presented by its original closed immersion, over the explicit ground arrow. -/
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

def On (k : Z ⟶ SpecOf K) (a : ℤ) : Prop :=
  let : Z.Over (Spec (.of K)) := ⟨k⟩
  Value K (O Z) 2 a

theorem presentation [X.Over (Spec (.of K))]
    (e : p ≫ fieldMap K = X ↘ Spec (.of K)) (data : SmoothingData p D B E C T n)
    (m : Y ⟶ X) [IsClosedImmersion m] (w : D = m.ker)
    {k : Z ⟶ SpecOf (Geometric K)} {g : Z ⟶ Y}
    (h : IsPullback g k (m ≫ p) (ofRing (genericMap K)))
    {a : ℤ} (v : Value K (O (D ⊔ T).subscheme) 2 a) : On k a := by
  have u : D.subschemeι.ker = m.ker := D.ker_subschemeι.trans w
  have := IsClosedImmersion.isIso_lift _ _ u
  let l := IsClosedImmersion.lift D.subschemeι m u.le
  have b : IsPullback l (m ≫ p) (baseMap D p) (𝟙 _) := by
    apply IsPullback.of_horiz_isIso
    exact ⟨by rw [baseMap,← Category.assoc,IsClosedImmersion.lift_fac,Category.comp_id]⟩
  have r := h.paste_horiz b
  rw [Category.comp_id] at r
  let : Z.Over (Spec (.of (Geometric K))) := ⟨k⟩
  exact smooth_value (Y:=Z) e data r v

end
end EPI.Incidence.Coble.CurveEuler
