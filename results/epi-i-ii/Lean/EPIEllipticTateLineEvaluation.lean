import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Theta.Product
import TauCeti.Analysis.Normed.Module.InfiniteSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Finite-dimensional scalar theta sections and their point evaluations. The coefficient multiplier is the inverse of the functional multiplier. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)


abbrev Space (q c : Kˣ) (d : ℕ) := tateThetaCoefficients q c d

def value (hq : ‖(q : K)‖ < 1) (hd : 0 < d) (u : Kˣ) : Space q c d →ₗ[K] K where
  toFun f := ∑' i, f.val i * ↑(u^i)
  map_add' f g := by
    simp only [Submodule.coe_add,Pi.add_apply,add_mul]
    exact (summable_tateThetaCoefficients q c hq hd f u).tsum_add
      (summable_tateThetaCoefficients q c hq hd g u)
  map_smul' r f := by
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_assoc,tsum_mul_left]

theorem series (hd : 0 < d) (f : Space q c d) (u : Kˣ) :
    HasSum (fun i : ℤ => f.val i * ↑(u^i)) (value hq hd u f) :=
  (summable_tateThetaCoefficients q c hq hd f u).hasSum

theorem recurrence (hd : 0 < d) (f : Space q c d) (u : Kˣ) :
    value hq hd (q*u) f = ↑(c⁻¹ * u^(-(d:ℤ))) * value hq hd u f :=
  (series hq hd f _).unique
    (hasSum_tateThetaCoefficients_mul q c d f u (series hq hd f u))

def single (q c : Kˣ) : Space q c 1 :=
  ⟨fun n => tateThetaCoeff q n * ((-c:Kˣ):K)^n,by simpa only [neg_neg] using tateThetaCoeff_mul_zpow_mem q (-c)⟩

theorem value_single (c u : Kˣ) :
    value hq (by decide) u (single q c) = tateTheta q (-c*u) := by
  apply (series hq _ _ _).unique
  simpa only [Units.val_zpow_eq_zpow_val,single] using hasSum_tateThetaCoeff_mul_zpow q (-c) u hq

end
end EPI.Elliptic.TateLine
