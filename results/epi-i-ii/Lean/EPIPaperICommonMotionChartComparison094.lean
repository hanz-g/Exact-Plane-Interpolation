import EPIPaperICommonMotionParameterSpeed094
import EPIPaperICommonMotionConstantVelocities094

/-! I 2.6. Vertical correction and comparison along all moving centres. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}
open EPI.Incidence.NormalDirections
open TauCeti.AlgebraicGeometry
open EPI.ExtRow
open EPI.Incidence.NormalDirections.Nested
variable {Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Explicit correction in the vertical tangent plane. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  (π : X ⟶ Y) [π.IsOver (Spec (.of K))] {ι : Type*} (E : ι → X.IdealSheafData)
  (a : axesOn E (baseForms K π)) (i : ι) (y : (E i).subscheme)
variable [(baseForms K π).IsFinitePresentation]
  [(X.relativeDifferentials K).IsFinitePresentation]
  (p : PointChart K π E a i y)

/-- Construct the vertical correction, prescribing its two
values on the exceptional equation and the slope. -/
theorem vertical_correction
    (v : (functional (baseForms K π)).presheaf.stalk ((E i).subschemeι y))
    (c : Fin 2 → X.presheaf.stalk ((E i).subschemeι y))
    (r : X.presheaf.stalk ((E i).subschemeι y))
    (rel : dualAt (baseForms K π) _ v (p.base (p.σ 1)) - c (p.σ 1) =
      p.t * (dualAt (baseForms K π) _ v (p.base (p.σ 0)) - c (p.σ 0)) +
        equation (E i) _ p.s * r) :
    ∃ θ : (tangent K X).presheaf.stalk ((E i).subschemeι y), ∀ k,
      dualAt (baseForms K π) _ (v - (fieldMap K π).stalkₗ _ θ) (p.base k) = c k := by
  let x := (E i).subschemeι y
  let d := dualAt (baseForms K π) x v (p.base (p.σ 0)) - c (p.σ 0)
  let l : Module.Dual (X.presheaf.stalk x) ((X.relativeDifferentials K).presheaf.stalk x) :=
    p.top.constr (X.presheaf.stalk x) (fun k => if k = 0 then d else r)
  have l₀ : l (p.top 0) = d := by simp [l]
  have l₁ : l (p.top 1) = r := by simp [l]
  obtain ⟨θ,hθ⟩ := (dualAt (X.relativeDifferentials K) x).surjective l
  refine ⟨θ,fun k => ?_⟩
  rw [map_sub,LinearMap.sub_apply,fieldMap,transpose_stalk,hθ]
  obtain ⟨k,rfl⟩ := p.σ.surjective k
  fin_cases k
  · erw [jacobian_first K π E a i y p,l₀]
    exact sub_sub_cancel _ _
  erw [jacobian_second K π E a i y p,map_add,_root_.map_smul,_root_.map_smul,l₀,l₁,smul_eq_mul,smul_eq_mul]
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp rel).trans (add_comm _ _))
end

section
/-! Paper I, Proposition 2.6. The differential of the incidence relation gives the velocity. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  [Y.Over (Spec (.of K))] [Z.Over (Spec (.of K))]
  (j : X ⟶ Z) [j.IsOver (Spec (.of K))] (g : Z ⟶ Y) [g.IsOver (Spec (.of K))]
  {π : X ⟶ Y} [π.IsOver (Spec (.of K))] (h : j ≫ g = π)
  {ι : Type*} (E : ι → X.IdealSheafData) (a : axesOn E (baseForms K π))
  (i : ι) (y : (E i).subscheme) (p : PointChart K π E a i y)
  (e : Γ(Z,⊤)) (c : Fin 2 → K)

/-- Usual affine incidence equation for the moving blowup.
Only local functions on the total space and the prescribed fibre
chart occur. Either affine chart of the exceptional line is allowed. -/
def movingPoint : Prop :=
  let x := (E i).subschemeι y
  let z := j x
  let w := fun k => totalGerm j g h x (p.w k) -
    algebraMap K (Z.presheaf.stalk z) (c k) * scalarGerm z e
  ∃ T : Z.presheaf.stalk z, j.stalkMap x T = p.t ∧ w (p.σ 1) = T * w (p.σ 0)

variable [(baseForms K π).IsFinitePresentation] [(baseForms K j).IsFinitePresentation]
  (u : (functional (baseForms K j)).presheaf.stalk ((E i).subschemeι y))

omit [j.IsOver (Spec (.of K))] in
theorem total_velocity (k : Fin 2) :
    dualAt (baseForms K π) _
      ((transposeMap (totalForms K j g h)).stalkₗ ((E i).subschemeι y) u) (p.base k) =
        speed K j _ (dualAt (baseForms K j) _ u)
          (totalGerm j g h ((E i).subschemeι y) (p.w k)) := by
  refine (transpose_stalk (totalForms K j g h) _ u (p.base k)).trans ?_
  rw [p.base_eq,totalForms_value]
  rfl

variable [(X.relativeDifferentials K).IsFinitePresentation]

theorem moving_correction
    (m : movingPoint K j g h E a i y p e c)
    (zero : j.stalkMap ((E i).subschemeι y) (scalarGerm (j ((E i).subschemeι y)) e) = 0)
    (one : speed K j _ (dualAt (baseForms K j) _ u)
      (scalarGerm (j ((E i).subschemeι y)) e) = 1) :
    ∃ θ : (tangent K X).presheaf.stalk ((E i).subschemeι y), ∀ k,
      dualAt (baseForms K π) _
        ((transposeMap (totalForms K j g h)).stalkₗ _ u - (fieldMap K π).stalkₗ _ θ)
        (p.base k) = algebraMap K (X.presheaf.stalk ((E i).subschemeι y)) (c k) := by
  obtain ⟨T,hT,hm⟩ := m
  let x := (E i).subschemeι y
  let v := dualAt (baseForms K j) x u
  refine vertical_correction K π E a i y p _ _ (speed K j x v T) ?_
  rw [total_velocity,total_velocity]
  have H := speed_relation K j x v _ _ _ _ _ _ zero one hm
  rw [hT,totalGerm_restrict,p.first,Scheme.Hom.stalkMap_algebraMap,
    Scheme.Hom.stalkMap_algebraMap] at H
  exact H
end

section
/-! Paper I, Proposition 2.6. KS comparison for the actual family on charts. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  [Y.Over (Spec (.of K))] [Z.Over (Spec (.of K))]
  (j : X ⟶ Z) [j.IsOver (Spec (.of K))] (g : Z ⟶ Y) [g.IsOver (Spec (.of K))]
  {π : X ⟶ Y} [π.IsOver (Spec (.of K))] (h : j ≫ g = π)
  [IsClosedImmersion j] [Smooth (X ↘ Spec (.of K))]
  (t : Parameter j) [(surface K j t).E.IsFinitePresentation]
  (e : Γ(Z,⊤)) (he : Induced j e t)
  {ι : Type*} [Fintype ι] (E : ι → X.IdealSheafData) [HasBiproduct (slots E)]
  (a : axesOn E (baseForms K π)) [(baseForms K π).IsFinitePresentation]
  [∀ i, ((Scheme.Modules.pullback (E i).subschemeι).obj (baseForms K π)).IsFinitePresentation]

/-- A family of blowups with the indicated velocities is specified by
the ordinary incidence equations, in a neighbourhood of each point
above the centres. -/
def movingCentres (d : ι → Fin 2 → K) : Prop :=
  ∀ (i : ι) (y : (E i).subscheme), ∃ p : PointChart K π E a i y,
    movingPoint K j g h E a i y p e (d i)

include he in
theorem moving_charts
    (w : unitLine X ⟶ functional (baseForms K π)) (v : unitLine X ⟶ ⨁ (slots E))
    (c b : ι → Fin 2 → K) (hv : hasVelocity K E v c)
    (hw : hasVelocity K E (w ≫ sample E a) b)
    (m : movingCentres K j g h e E a (c-b)) :
    chartMotions (fieldMap K π) (sample E a) (ksExtension K (surface K j t))
      (transposeMap (totalForms K j g h)) w v := by
  refine velocity_to_charts K E a _ _ _ _ _ (total_field_left K j g h t) c b hv hw ?_
  intro i y
  obtain ⟨p,hp⟩ := m i y
  refine ⟨p.unique,p.base,p.axes,?_⟩
  intro u hu
  have : (X.relativeDifferentials K).IsFinitePresentation := by infer_instance
  have : (baseForms K j).IsFinitePresentation :=
    inferInstanceAs (surface K j t).E.IsFinitePresentation
  exact moving_correction K j g h E a i y p e ((c-b) i) u hp
    (scalarGerm_zero j t e he _) (speed_parameter K j _ t e he u hu)
end

end
end EPI.Incidence.PlaneMotion
