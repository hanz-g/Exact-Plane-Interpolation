import EPI.ConicResidue

/-! The residue of the penultimate term factors through four linear
tests. None of the maps requires a choice of lift depending regularly on time. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

variable {v : Diagram}

variable {o : Cluster K} {e : ℕ}

open EPI.Collision LinearMap Trace

theorem descend {L M N : Type*} [AddCommGroup L] [Module K L]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (A : L →ₗ[K] M) (B : L →ₗ[K] N) (h : ker A ≤ ker B) :
    ∃ D : M →ₗ[K] N, ∀ t, D (A t) = B t := by
  obtain ⟨D,hD⟩ := LinearMap.exists_extend (((ker A).liftQ B h).comp
    (A.quotKerEquivRange.symm.toLinearMap))
  refine ⟨D,fun t => ?_⟩
  have z := DFunLike.congr_fun hD (A.quotKerEquivRange ((ker A).mkQ t))
  change D (A.quotKerEquivRange (Submodule.Quotient.mk t)).val =
    (ker A).liftQ B h (A.quotKerEquivRange.symm (A.quotKerEquivRange _)) at z
  rw [A.quotKerEquivRange_apply_mk, LinearEquiv.symm_apply_apply] at z
  exact z

abbrev Tests (K : Type*) [Field K] :=
  R K × Polynomial K × Polynomial K × Polynomial K

namespace Model
variable (w : Model o s)

def tests (j : ℕ) : R K →ₗ[K] Tests K :=
  (top (o.v.rest j)).prod ((checkEdge j o.v.p s w.x 0).prod
    ((checkEdge j o.v.q s w.y 0).prod (checkEdge j o.v.r s w.z w.h)))

theorem factor (j : ℕ) : ∃ D : Tests K →ₗ[K] Row o.jets (o.v.l+j),
    ∀ f : R K, f.totalDegree ≤ o.v.rest (j+1) →
      D (w.tests (j+1) f) = residue o (o.v.l+j) (w.divisor (j+1)*f) := by
  let V := restrictTotalDegree (Fin 2) K (o.v.rest (j+1))
  let B := (residue o (o.v.l+j)).comp (mulLeft K (w.divisor (j+1)))
  have e : ker ((w.tests (j+1)).domRestrict V) ≤ ker (B.domRestrict V) := by
    intro f hf
    rw [LinearMap.mem_ker,domRestrict_apply,tests] at hf
    exact w.killed j ((mem_restrictTotalDegree ..).mp f.property)
      (congrArg Prod.fst hf) (congrArg (fun y => y.2.1) hf)
      (congrArg (fun y => y.2.2.1) hf) (congrArg (fun y => y.2.2.2) hf)
  obtain ⟨D,h⟩ := descend _ _ e
  exact ⟨D,fun f b => h ⟨f,(mem_restrictTotalDegree ..).mpr b⟩⟩

end Model

end
end EPI.Quartet.Conic
