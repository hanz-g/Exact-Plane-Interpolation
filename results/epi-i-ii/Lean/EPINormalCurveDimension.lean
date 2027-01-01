import EPIOrdinaryProjective
import EPIStrictInvertible
import EPIActualNormalSystem

/-! For the normal bundle, higher vanishing follows from the dimension
of the divisor itself. No estimate for weighted plane systems is required. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [pr : X.IsProjectiveOver K] {I : X.IdealSheafData}
include pr

theorem curve_higher (H : topologicalKrullDim X ≤ 2) (e : I.IsEffectiveCartier)
    (F : I.subscheme.Modules) [F.IsQuasicoherent] (q : ℕ) :
    Subsingleton (Cohomology F (q+2)) := by
  let _ := overClosed K I
  have : I.subschemeι.IsOver (Spec (CommRingCat.of K)) := ⟨rfl⟩
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  apply Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt K
  apply lt_of_le_of_lt (e.topologicalKrullDim_subscheme_le (d:=1) H)
  exact_mod_cast (show 1 < q + 2 by omega)

theorem normal_higher (H : topologicalKrullDim X ≤ 2) (e : I.IsEffectiveCartier)
    {M : X.Modules} (t : HasNativeCofinalFrames M)
    (b : restricted I M ≅ normal I) (q : ℕ) :
    Subsingleton (Cohomology (normal I) (q+2)) := by
  apply (Scheme.Modules.subsingleton_cohomology_congr b (q+2)).mp
  have : M.IsQuasicoherent := inferInstanceAs (bundle M t).obj.IsQuasicoherent
  exact curve_higher K H e (restricted I M) q

end
end EPI.ActualNormalConnecting
