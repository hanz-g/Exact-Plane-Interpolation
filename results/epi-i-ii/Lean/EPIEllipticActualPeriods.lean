import EPIPaperIFormalEllipticRanks

/-! Exhibit compatible series over each embedding, with independently prescribed higher coefficients. -/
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

open PowerSeries

def perturb (x : K) (p : PowerSeries K) := PowerSeries.C x + p * PowerSeries.X

theorem perturb_constant (x : K) (p : PowerSeries K) :
    constantCoeff (perturb x p) = x := by simp [perturb]

def periodUnit (D : Coble.Div) (n : ℤ) (σ : Fin 9 → Fin 9)
    (f : Fld →+* K) (p : PowerSeries K) : (PowerSeries K)ˣ :=
  (show IsUnit (perturb (f (scalar D n σ)) p) by
    rw [isUnit_iff_constantCoeff,perturb_constant,isUnit_iff_ne_zero,
      map_ne_zero_iff f f.injective]
    exact scalar_ne _ _ _).unit

def family (D : Coble.Div) (n : ℕ) (σ : Fin 9 → Fin 9)
    (f : Fld →+* K) (p q z : PowerSeries K) : TateData K D n where
  base := f
  label := σ
  low := periodUnit D n σ f p
  high := periodUnit D (n+1) σ f q
  trace := perturb (f traceParam) z
  left := by simp [periodUnit,perturb_constant]
  right := by simp [periodUnit,perturb_constant]
  common := by rw [perturb_constant]

theorem complex_family (D : Coble.Div) (n : ℕ) (σ : Fin 9 → Fin 9) :
    ∃ c : TateData ℂ D n, c.label = σ ∧ c.base = Marked.embed ℂ :=
  ⟨family D n σ (Marked.embed ℂ) 0 0 0,rfl,rfl⟩

end
end EPI.Elliptic
