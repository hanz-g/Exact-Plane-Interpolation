import EPIPaperIOriginalX0PulledSectionNaturality
import EPIPaperIActualPlaneChartZeroTwistFrame
import EPISchemeClosedTopSectionQuotient
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! The two homogeneous-section consequences of the smaller pullback API.
The closed restriction is detected on any open containing its support. -/
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.SchemeClosedSupportGamma
universe u

theorem closedUnit_app_top_eq_zero_iff {X : Scheme.{u}} (J : X.IdealSheafData)
    (M : X.Modules) (W : X.Opens) (h : (J.support : Set X) ⊆ (W : Set X))
    (t : Γ(M, ⊤)) :
    let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app M
    q.app (⊤ : X.Opens) t = 0 ↔ q.app W (M.presheaf.map (homOfLE le_top).op t) = 0 := by
  let i := J.subschemeι
  let F := (pullback i).obj M
  let q := (pullbackPushforwardAdjunction i).unit.app M
  let l : W ⟶ (⊤ : X.Opens) := homOfLE le_top
  let r := ((TopologicalSpace.Opens.map i.base).map l).op
  let back : i ⁻¹ᵁ (⊤ : X.Opens) ⟶ i ⁻¹ᵁ W :=
    homOfLE fun x _ => h (J.range_subschemeι ▸ Set.mem_range_self x)
  let _ : IsIso r := ⟨back.op, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have inj := (ConcreteCategory.bijective_of_isIso (F.presheaf.map r)).injective
  have hn : q.app W (M.presheaf.map l.op t) = F.presheaf.map r (q.app ⊤ t) :=
    q.mapPresheaf.naturality_apply l.op t
  change q.app ⊤ t = 0 ↔ q.app W (M.presheaf.map l.op t) = 0
  rw [hn]
  exact ⟨fun h₀ => h₀ ▸ map_zero _, fun h₀ => inj (h₀.trans (map_zero _).symm)⟩

end EPI.SchemeClosedSupportGamma

namespace EPIPaperI.OriginalX0PulledSectionNaturality

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K)

def pulledHomogeneous (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) :
    Γ(pulledTwist π d, (⊤ : Y.Opens)) :=
  pullAtTop π d (Proj.toTwistingSheaf (grade K) (rfl : (d : ℤ) = (d : ℤ)) ⊤ ⟨F, hF⟩)

/-- A genuine homogeneous section pulled to Y restricts to the original
coefficient (π.app X₀)(F/X₀ᵈ) times the same pulled X₀ frame section. -/
theorem pulledHomogeneous_restrict_eq_frame (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) :
    (pulledTwist π d).presheaf.map
      (homOfLE (show chartPreimage π ≤ (⊤ : Y.Opens) from le_top)).op
        (pulledHomogeneous π d F hF) =
      (π.app (originalOpen K)).hom (frameCoefficient K d F hF) • pulledX₀Frame π d :=
  (pullAtTop_restrict₀ π d _).trans
    ((congrArg (pullAt π d (originalOpen K)) (homogeneous_restriction_eq_frame K d F hF)).trans
      (pullAt_smul π d (originalOpen K) (frameCoefficient K d F hF) (x₀Frame K d)))

/-- Reverse implication only. Actual closed coefficient zero suffices for
actual closed-unit vanishing. No isomorphism of the pulled frame or closed
structure module is needed for this direction. -/
theorem pulledHomogeneous_closedUnit_top_zero_of_closed_coefficient_zero
    (J : Y.IdealSheafData)
    (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y))
    (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d)
    (hz : EPI.SchemeClosedTopSectionQuotient.closedTopReadback J (chartPreimage π) hW
      ((π.app (originalOpen K)).hom (frameCoefficient K d F hF)) = 0) :
    ((pullbackPushforwardAdjunction J.subschemeι).unit.app (pulledTwist π d)).app
      (⊤ : Y.Opens) (pulledHomogeneous π d F hF) = 0 := by
  let M := pulledTwist π d
  let W := chartPreimage π
  let i := J.subschemeι
  let N := (pushforward i).obj ((pullback i).obj M)
  let q : M ⟶ N := (pullbackPushforwardAdjunction i).unit.app M
  let a := (π.app (originalOpen K)).hom (frameCoefficient K d F hF)
  let t := pulledHomogeneous π d F hF
  have ha : a ∈ J.sections W :=
    (EPI.SchemeClosedTopSectionQuotient.closedTopReadback_eq_zero_iff J W hW a).mp hz
  have hk : (i.app W).hom a = 0 := J.mem_sections_iff.mp ha
  apply (EPI.SchemeClosedSupportGamma.closedUnit_app_top_eq_zero_iff J M W hW t).mpr
  calc
    _ = q.app W (a • pulledX₀Frame π d) :=
      congrArg (fun y : Γ(M, W) => q.app W y) (pulledHomogeneous_restrict_eq_frame π d F hF)
    _ = a • q.app W (pulledX₀Frame π d) := q.app_smul a (pulledX₀Frame π d)
    _ = 0 := by
      change (i.app W).hom a • (show Γ((pullback i).obj M, i ⁻¹ᵁ W) from
        q.app W (pulledX₀Frame π d)) = 0
      rw [hk, zero_smul]

end
end EPIPaperI.OriginalX0PulledSectionNaturality
