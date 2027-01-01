import EPIEllipticLaurentContinuity
import EPIEllipticThetaKernel

/-! Remove all continuity hypotheses by using the X-adic Laurent field with discrete residue field. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

open scoped PowerSeries.WithPiTopology
variable {S : Type*} [Field S] {f : PowerSeries K →+* S} {P R T : Sˣ}
variable {a c : ℤ → ℤ → S} {i : Index n l}

open scoped LaurentSeries
open WithZero Filter Topology

abbrev includePS (K : Type*) [Field K] := algebraMap (PowerSeries K) (LaurentSeries K)

def parameter (K : Type*) [Field K] : (LaurentSeries K)ˣ :=
  Units.mk0 (includePS K X) ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr X_ne_zero)

def twist (h : ℤ) (L : (PowerSeries K)ˣ) (P : (LaurentSeries K)ˣ) :=
  unitMap (includePS K) L / P^h

def rawSpace (n : ℕ) (h N : ℤ) (r : ℕ → ℤ) (L : (PowerSeries K)ˣ)
    (P : (LaurentSeries K)ˣ) (ξ : PowerSeries K) :=
  theta n h N r (parameter K) (twist h L P) P (includePS K ξ)

theorem raw_equivalence (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (L : (PowerSeries K)ˣ) (P : (LaurentSeries K)ˣ) (ξ : PowerSeries K) (r : ℕ → ℤ) :
    Nonempty (rawSpace n h N r L P ξ ≃ₗ[LaurentSeries K]
      LinearMap.ker (table n h N l r L ξ (includePS K))) := by
  let : TopologicalSpace K := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  have hf : Continuous (includePS K) := laurent_continuous
  have w : unitMap (includePS K) L = twist h L P * P^h := by rw [twist,div_mul_cancel]
  exact record_equivalence b p m hf (show includePS K X = (parameter K).val from rfl) w ξ r

end
end EPI.Elliptic
