import EPIPaperICommonNormalDirectionsCohomology094
import EPIPaperICommonNormalDirectionsCech094
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-! I, 2.6. The transition formula for the actual restriction to each curve. -/

namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
open CategoryTheory.Limits Opposite
open TauCeti TauCeti.CategoryTheory
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  {ι : Type u} (U : ι → X.Opens)
open EPI.ActualNormalConnecting

section
/-! Paper I, Proposition 2.6. Actual normal transitions on a Cartier divisor, evaluated on its equations. -/
variable (I : X.IdealSheafData)

theorem normalImage_quasi (d : I.IsEffectiveCartier) : (normalImage I).IsQuasicoherent := by
  let _ := conormal_finite d
  have hq : (normal I).IsQuasicoherent := by
    change (functional (conormal I)).IsQuasicoherent
    infer_instance
  exact isQuasicoherent_pushforward (normal I) I.subschemeι

/-- The transition vector fields read in one normal direction. -/
def normalTransition (z : transitions K U (tangent K X)) :
    transitions K U (normalImage I) :=
  mapTransition K U (normalMap K I) z

/-- On each double overlap the actual normal cocycle sends the class of a local
equation to the derivative of that equation reduced modulo the curve. -/
theorem normalTransition_value (z : transitions K U (tangent K X))
    (a : Fin 2 → ι) (s : Γ(I.sheaf, overlapOpen U a)) :
    value (conormal I) (entry K U (normalTransition K U I z) a)
        (I.subschemeι.pullbackSections I.sheaf (overlapOpen U a) s) =
      I.subschemeι.app (overlapOpen U a)
        (act K (entry K U z a) (I.sheafι.app (overlapOpen U a) s)) := by
  unfold normalTransition
  rw [entry_map]
  exact normalMap_value K I (overlapOpen U a) (entry K U z a) s
end

section
/-! Paper I, Proposition 2.6. Identification of the normal obstruction on the curves with the second arrow in (2.2). -/
variable (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
  (hc : ⨆ i, U i = ⊤)
  {J : Type*} (C : J → X.IdealSheafData) (d : ∀ j, (C j).IsEffectiveCartier)

/-- Compute the image of a transition on each curve by taking the class
of the cocycle evaluated by `normalTransition_value`. -/
def curveClass (I : X.IdealSheafData) (h : I.IsEffectiveCartier)
    (z : transitions K U (tangent K X)) : Cohomology (normal I) 1 :=
  let _ := normalImage_quasi I h
  onCurve K I 1 (transitionClass K U hU hc (normalTransition K U I z))

theorem simultaneous_transition_class [LocallyOfFinitePresentation (X ↘ Spec (.of K))]
    (z : transitions K U (tangent K X)) :
    (fun j => curveClass K U hU hc (C j) (d j) z) =
      normalArrow K C (transitionClass K U hU hc z) := by
  funext j
  let _ := normalImage_quasi (C j) (d j)
  exact congrArg (onCurve K (C j) 1)
    (transition_natural K U hU hc (normalMap K (C j)) z)

/-- A transition has trivial normal class on a given curve exactly when
one can cancel its normal entries by changing the local lifts. -/
theorem normal_zero_iff (I : X.IdealSheafData) (h : I.IsEffectiveCartier)
    (z : transitions K U (tangent K X)) :
    curveClass K U hU hc I h z = 0 ↔
      ∃ a : (cochains K U (normalImage I)).X 0,
        (cochains K U (normalImage I)).toCycles 0 1 a = normalTransition K U I z := by
  let _ := normalImage_quasi I h
  exact (map_eq_zero_iff _ (onCurve K I 1).injective).trans
    (transition_zero_iff K U hU hc (normalTransition K U I z))
end

end
end EPI.Incidence.NormalDirections.Tangent
