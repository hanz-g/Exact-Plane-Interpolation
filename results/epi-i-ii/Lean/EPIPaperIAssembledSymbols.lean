import EPIPaperITotalSpaceAtlas

/-! The filtered section on the divisor is constructed from local
equations and their first transition data. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
universe u v w

variable {K : Type u} [Field K]
namespace FlagAtlas
variable (C : FlagAtlas K) {q p a b w : ℕ}

namespace Total
variable {C} (L : C.Total q) {f y : ∀ i, (L.X i).total}

def fits (y : ∀ i, (L.X i).total) (p a b w : ℕ) : Prop :=
  ∀ i j, j ≤ w/q → profileIdeals ((L.X i).red (y i)) q p a b j ≤ C.I i j

theorem assembled (hq : 0 < q) (co : L.coherent f w) (flag : L.fits y p a b w)
    (h : ∀ i, f i ∈ allowed (L.X i).x (y i) (L.X i).t q p a b w) :
    (fun i => (L.X i).read hq (allowed_le _ _ _ _ _ _ _ _ (h i))) ∈ C.space (w/q) := by
  refine ⟨fun i j => ?_, L.consistent hq co _⟩
  apply flag i j.val (Nat.le_of_lt_succ j.isLt)
  exact ((L.X i).read_flag hq (allowed_le _ _ _ _ _ _ _ _ (h i)) (y i) p a b).mpr (h i) j

theorem higher (hq : 0 < q) (co : L.coherent f w) (flag : L.fits y p a b w)
    (h : ∀ i, f i ∈ allowed (L.X i).x (y i) (L.X i).t q p a b w)
    (van : C.space (w/q) = ⊥) (i : C.chart) :
    f i ∈ initialWeightIdeal (L.X i).x (L.X i).t q (w+1) := by
  have mem := L.assembled hq co flag h
  rw [van, Submodule.mem_bot] at mem
  exact ((L.X i).read_zero hq (allowed_le _ _ _ _ _ _ _ _ (h i))).mp (congrFun mem i)

end Total

end FlagAtlas
end
end EPI.Incidence.Coble.TwoWeights
