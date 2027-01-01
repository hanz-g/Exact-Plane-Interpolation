import EPIPaperICommonCoordinateReciprocal
import EPIPaperICommonCompletionPairedNodes

/-! I, §7.1. The four formal arcs in a single coordinate and the two completed nodes. -/

namespace EPI.FastChain.Coordinate
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open IsLocalRing Polynomial
universe u
variable {K : Type u} [Field K] {R Z : Scheme.{u}}
    {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R}

section
/-! I, §7.1. The four formal parameters attached to the marked projective coordinate. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
namespace Reciprocal
variable (A : Reciprocal D)

def atLast : line K ⟶ R := polynomialChartι K 0 ≫ A.e.inv

instance : IsOpenImmersion A.atLast := by unfold atLast; infer_instance

theorem zero_last : pt 0 ≫ A.atLast = D.q 3 := by
  rw [atLast,← Category.assoc,pt_chart,← A.last,Category.assoc,Iso.hom_inv_id,Category.comp_id]

def branch (i : Fin 3) := Completion.arc (A.z i) ≫ A.j

def lastBranch := Completion.arc 0 ≫ A.atLast

theorem parameter (i : Fin 3) : Completion.parameter (A.branch i) :=
  let _ := A.openImmersion
  (Completion.arc_param _).open_image A.j

theorem lastParameter : Completion.parameter A.lastBranch :=
  (Completion.arc_param _).open_image A.atLast

theorem at_branch (i : Fin 3) : Completion.center K ≫ A.branch i = D.q i.castSucc := by
  rw [branch,← Category.assoc,Completion.arc_at,A.attached]

theorem at_last : Completion.center K ≫ A.lastBranch = D.q 3 := by
  rw [lastBranch,← Category.assoc,Completion.arc_at,A.zero_last]

end Reciprocal
end

section
/-! I, §7.1. The two completed nodes of the marked four-point line in these coordinates. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
namespace Reciprocal
variable (A : Reciprocal D) [IsSeparated ρ] [IsSeparated b]

abbrev longPoint (D : FourPoint ρ p b) := D.ν (D.q 0 (closedPoint K))

abbrev shortPoint (D : FourPoint ρ p b) := D.ν (D.q 2 (closedPoint K))

theorem longPair : Completion.PairedAt (longPoint D) (A.branch 0 ≫ D.ν)
    (A.branch 1 ≫ D.ν) :=
  Completion.paired_left D (A.parameter 0) (A.parameter 1) (A.at_branch 0) (A.at_branch 1)

theorem shortPair : Completion.PairedAt (shortPoint D) (A.branch 2 ≫ D.ν)
    (A.lastBranch ≫ D.ν) :=
  Completion.paired_right D (A.parameter 2) A.lastParameter (A.at_branch 2) A.at_last

end Reciprocal
end

end
end EPI.FastChain.Coordinate
