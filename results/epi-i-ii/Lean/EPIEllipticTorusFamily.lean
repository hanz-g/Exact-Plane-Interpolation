import EPIPaperITorusJetRanks

/-! Higher coefficients of the two multipliers are free. The point stays away from the branch locus. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

open PowerSeries Module
variable {D : Coble.Div} {A : Powers} {z : ℚ}

def Torus.ofSeries (D : Coble.Div) (σ : Fin 9 → Fin 9)
    (f : Fld →+* K) (p v : PowerSeries K) : Torus K D where
  base := f
  label := σ
  pointRoot := (show IsUnit (perturb (f (w^(-2:ℤ))) p) by
    rw [isUnit_iff_constantCoeff,perturb_constant,isUnit_iff_ne_zero,map_ne_zero_iff f f.injective]
    exact zpow_ne_zero _ w_ne).unit
  line := periodUnit D 0 σ f v
  start := perturb_constant _ _
  lineStart := perturb_constant _ _

theorem Torus.complex (D : Coble.Div) (σ : Fin 9 → Fin 9) :
    ∃ s : Torus ℂ D, s.label = σ ∧ s.base = Marked.embed ℂ :=
  ⟨Torus.ofSeries D σ (Marked.embed ℂ) 0 0,rfl,rfl⟩

theorem Torus.point_start (s : Torus K D) :
    constantCoeff s.point.val = s.base ((w^4)⁻¹) := by
  rw [point,Units.val_pow_eq_pow_val,map_pow,s.start,← map_pow,zpow_neg,zpow_ofNat,
    inv_pow,← pow_mul]

theorem Torus.unramified (s : Torus K D) : IsUnit (s.point.val - 1) := by
  have h : w^4 ≠ 1 := period_order (RingHom.id _) 4 (by decide)
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,map_sub,map_one,s.point_start,
    sub_ne_zero]
  intro e
  exact h (inv_eq_one.mp (s.base.injective (e.trans s.base.map_one.symm)))

end
end EPI.Elliptic
