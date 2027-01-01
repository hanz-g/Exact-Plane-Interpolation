import EPIPaperICommonNefPlaneTower093
import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveSpace
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Canonical
import EPIPaperICommonTracePointFormula094

/-! I 2.6. Calculate the class of top-degree differential forms. -/

namespace EPI.Incidence.SurfaceTrace
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open TauCeti.AlgebraicGeometry.BlowupTower
open TopologicalSpace AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]

section
/-! Paper I, Proposition 2.6. The canonical bundle at the base of the tower. -/
variable {V : Type u} [AddCommGroup V] [Module K V] (hV : Module.finrank K V = 3)
  [SmoothOfRelativeDimension 2 (Proj (homogeneousSubmodule K V) ↘ Spec (.of K))]
include hV

theorem canonical_plane :
    mk ((Proj (homogeneousSubmodule K V)).canonicalBundle K 2) = line K V ^ (-3:ℤ) := by
  have := Module.finite_of_finrank_eq_succ hV
  let b : Module.Basis (Fin (2+1)) K V := Module.finBasisOfFinrankEq K V hV
  refine Eq.trans ?_ (lineBundleClass_twistingSheaf_eq_zpow K V (-3))
  apply mk_eq_mk_iff.mpr
  exact ⟨eqToIso (Scheme.canonicalBundle_obj K _ 2) ≪≫ b.differentialFormsIsoTwistingSheaf⟩
end

section
/-! Paper I, Proposition 2.6. Exact identification of the dualizing line with the top forms. -/
variable [IsAlgClosed K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
  (hV : Module.finrank K V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T) [T.toBase.IsOver (Spec (.of K))]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
include hV hT

theorem canonical_total :
    mk (X.canonicalBundle K 2) = totalClass (line K V) T (-3) (fun _ => -1) := by
  have := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  have : SmoothOfRelativeDimension 2 (Proj (homogeneousSubmodule K V) ↘ Spec (.of K)) := by
    change SmoothOfRelativeDimension 2 (projToSpec K V)
    simpa using smoothOfRelativeDimension_projToSpec K (Module.finBasisOfFinrankEq K V hV)
  have ht := comp_over T.toBase (Spec (.of K))
  obtain ⟨⟨g⟩,⟨hg⟩,_,_,z⟩ := canonical_tower (line K V) (canonical_plane hV) hT
  have e : g = _ := hg.symm.trans ht
  subst g
  exact z
end

end
end EPI.Incidence.SurfaceTrace
