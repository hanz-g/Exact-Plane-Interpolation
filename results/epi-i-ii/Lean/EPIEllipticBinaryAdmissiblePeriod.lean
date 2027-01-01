import EPIEllipticBinaryValuedModel

/-! No positive or negative power of a genuine period can equal a nonidentity integral unit. The actual marked point is such a unit. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


open scoped Classical


open EPI.Elliptic.TateLine (Germ Centre BinaryKernel ScalarKernel)
open EPI.Elliptic.Homogeneous (form)
variable {u : P₀ˣ}

open WithZero
open scoped NNReal

attribute [local instance] laurentRank
open scoped Valued


omit [CharZero K] in
theorem small_nome (K : Type*) [Field K] (v : 0 < t) : ‖(nome K t).val‖ < 1 := by
  have h : ‖(parameter K).val‖ < 1 := Valued.toNormedField.norm_lt_one_iff.mpr (v_parameter K)
  rw [nome,Units.val_zpow_eq_zpow_val,norm_zpow]
  exact lt_of_lt_of_eq
    (zpow_right_strictAnti₀ (norm_pos_iff.mpr (parameter K).ne_zero) h (show 0 < 4*(t:ℤ) by omega))
    (zpow_zero _)

omit [CharZero K] in
theorem point_off (v : 0 < t) (u : P₀ˣ) (w : IsUnit (u.val-1)) :
    TateLine.cl (nome K t) (point u) ≠ 1 := by
  intro z
  change (QuotientGroup.mk (point u) : TateLine.Point (nome K t)) = 1 at z
  rw [QuotientGroup.eq_one_iff] at z
  obtain ⟨j,r⟩ := z
  change nome K t ^ j = point u at r
  have h := congrArg (fun y : L₀ˣ => ‖y.val‖) r
  simp only [Units.val_zpow_eq_zpow_val,norm_zpow,Valued.toNormedField.norm_eq_one_iff.mpr
    (v_point u)] at h
  have j0 : j = 0 := (zpow_right_strictAnti₀ (norm_pos_iff.mpr (nome K t).ne_zero)
    (small_nome K v)).injective (h.trans (zpow_zero _).symm)
  rw [j0,zpow_zero] at r
  have e : includePS K u.val = 1 := congrArg Units.val r.symm
  exact (w.map (includePS K)).ne_zero (by rw [map_sub,e,map_one,sub_self])

omit [CharZero K] in
theorem marked_off (v : 0 < t) : TateLine.cl (nome K t) (s.root^2) ≠ 1 := by
  have e : s.root^2 = point s.point := by rw [Torus.root,Torus.point,point,unitMap,map_pow];rfl
  rw [e]
  exact point_off v s.point s.unramified

end
end EPI.Elliptic.Binary
