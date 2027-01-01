import EPIPaperILocalBounded

/-! One fixed pole space, tested before choosing the binary direction. Fibre projection is coefficientwise reduction at Q. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}

namespace Binary
open Polynomial
variable (r : PowerSeries K) (a : ℕ) (T : Submodule K (Binary K))

def residueField : PowerSeries K →ₐ[K] K where
  __ := PowerSeries.constantCoeff
  commutes' x := by
    rw [PowerSeries.algebraMap_apply]
    exact PowerSeries.constantCoeff_C _

def evaluate : Binary K →ₗ[K] K[X] := (mapAlgHom residueField).toLinearMap

theorem evaluate_apply (p : Binary K) : evaluate p = fibre p := rfl

theorem zero_fibre (p : Binary K) :
    fibre p = 0 ↔ ∀ j, PowerSeries.X ∣ p.coeff j := by
  rw [show fibre p = 0 ↔ ∀ n, (fibre p).coeff n = (0:K[X]).coeff n from
    ⟨fun e i => by rw [e],fun e => by ext i; exact e i⟩]
  simp only [fibre,coeff_map,coeff_zero,PowerSeries.X_dvd_iff]

def Detects (Z : Submodule K (Binary K)) : Prop :=
  ∀ q ∈ Z, (∀ j, PowerSeries.X ∣ q.coeff j) → q = 0

variable {r T} {Z : Submodule K (Binary K)}

theorem Detects.injective (h : Detects Z) :
    Function.Injective (evaluate.domRestrict Z) := by
  intro p q g
  change evaluate p.val = evaluate q.val at g
  have m : evaluate (p.val-q.val) = 0 := (map_sub (evaluate (K:=K)) p.val q.val).trans (sub_eq_zero.mpr g)
  exact Subtype.ext (sub_eq_zero.mp (h _ (Z.sub_mem p.property q.property)
    ((zero_fibre _).mp m)))

theorem Detects.no_loss (h : Detects Z) :
    finrank K (Z.map evaluate) = finrank K Z := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj h.injective

theorem Detects.polar (h : Detects Z) (l : ∀ q : Binary K, (X-C r)*q ∈ T → q ∈ Z) :
    Polar r T (Z.map evaluate) := by
  intro q g
  have m := l q g
  exact ⟨⟨q,m,rfl⟩,fun i => h _ m ((zero_fibre _).mp i)⟩

end Binary

end
end EPI.MovingZero
