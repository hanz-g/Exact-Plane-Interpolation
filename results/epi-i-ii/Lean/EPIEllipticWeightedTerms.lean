import EPIEllipticCoefficientConvergence

/-! A single grouped jet term after row and column normalization. No limit or free coefficient hypothesis. -/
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

def unitMap (f : PowerSeries K →+* S) (L : (PowerSeries K)ˣ) : Sˣ :=
  Units.map f.toMonoidHom L

def asColumn (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (T : Sˣ) :
    (ℤ → ℤ → S) →ₗ[S] (Index n l → S) where
  toFun c i := T.val ^ energy n h N l (freq N l i.1 i.2) i.1 i.1 * sample n N l c i
  map_add' _ _ := by funext i; simp [mul_add]
  map_smul' _ _ := by funext i; simp; ring

theorem atom_eval (f : PowerSeries K →+* S) (h v : ℤ) (j k : ℕ) (L : (PowerSeries K)ˣ)
    (ξ : PowerSeries K) (u : ℤ) (e : ℕ) :
    f (atom h v j k L ξ u e) = (unitMap f L).val ^ ((u-v)/h) *
      (jet (f ξ) e j * (u:S)^k) := by
  rw [atom,map_mul,map_mul,jet_map,map_pow,map_intCast]
  rw [← Units.val_zpow_eq_zpow_val,unitMap,← map_zpow]
  rfl

def weighted (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (T : Sˣ) (ξ : S) (c : ℤ → ℤ → S)
    (j k : ℕ) (y : ℤ × ℕ) : S :=
  T.val ^ energy n h N l y.1 y.2 j * c y.1 y.2 * (jet ξ y.2 j * (y.1:S)^k)

theorem scaled_term (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (t : f X = T.val) (g : Normalized n h N (unitMap f L) c) (ξ : PowerSeries K)
    (y : j ≤ n) (o : Labels h N i u e) (k : ℕ) :
    f (term n h N l (freq N l i.1 i.2) i.1 j k L ξ (u,e)) * asColumn n h N l T c i =
    weighted n h N l T (f ξ) c j k (u,e) := by
  by_cases z : j ≤ e
  · have w := shift_exponent b p m (label_props b N i.1 i.2) o y z
    rw [term,ite_eq_left ⟨o,z⟩,map_mul,atom_eval,map_pow,t,weighted]
    simp only [asColumn,LinearMap.coe_mk,AddHom.coe_mk]
    rw [g.value b i o,← w,zpow_add₀ T.ne_zero,zpow_natCast]
    ring
  rw [term,ite_eq_right (fun x => z x.2),map_zero,zero_mul,weighted]
  simp only [jet_above (f ξ) (by omega : e < j),zero_mul,mul_zero]

end
end EPI.Elliptic
