import EPIPaperILocalPencil

/-! Dense sets of curve germs are sufficient. Neither the pole spaces nor their lifts depend on the prescribed residual system. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp

namespace CentralJets
open MarkedCharts
variable {B T : Div} {z z' : TestRow A → K}

variable {H : Germ.Chart} {k : Ten × Fin 2} {M : Columns K}
  {W : Variables → PowerSeries K} {F : Coker v fast} {G : Coker v slow}


variable (X : Actual v fast f) (Y : Actual v slow s) (D : Div)
  (u : TestRow fast → K) (l : TestRow slow → K)
variable {ef es ts : ℤ} [Infinite K]

open EPI.MovingZero Filter LinearMap
open scoped Polynomial

variable {X D} {e : ℕ} {ρ : Coord f →ₐ[K] PowerSeries K}
    {U : Submodule K (Coord f)} [FiniteDimensional K U]

open EPI.Incidence.Coble.SmoothingWithArcs
variable {P : Fin 2 → K}

variable {S : Submodule K (EPI.MovingZero.Binary K)} {η : PowerSeries K} {t : K}

def DenseBinary (X : Actual v fast f) (D : Div) (s : Bin K) (q p a c e : ℕ) : Prop :=
  ∀ b : Coord f, b ≠ 0 → ∃ ρ : Coord f →ₐ[K] PowerSeries K,
    IntegralArc (tangentMap f) ρ ∧ constantCoeff (ρ b) ≠ 0 ∧ BinaryAt X D s q p a c e ρ

theorem DenseBinary.any [CharZero K] (h : DenseBinary X D s q p a c e)
    (pf : Prime f) (cop : IsRelPrime f s) (ha : 0 < a)
    (U : Submodule K (Coord f)) [FiniteDimensional K U] :
    ∃ u : TestRow fast → K, finrank K (space X D s u q p a c (a-1)) = 0 ∧
      min (finrank K U) e ≤ finrank K (U.map (output X D s u q p a c).mkQ) := by
  have := coord_domain pf
  obtain ⟨b,n,o⟩ := ordinary_open (tangentMap f) (U.map (multiplier f s c))
  obtain ⟨ρ,i,z,d⟩ := h b n
  exact d.choose cop ha i.faithful ((o ρ i z).all_lengths e).ge

theorem DenseBinary.choice [CharZero K] (h : DenseBinary X D s q p a c e)
    (pf : Prime f) (m : MarkedMeet.Crossing v f s P) (ha : 0 < a) (T : Div) :
    FastChoice X D T s q p a c (e:ℤ) := by
  have cop : IsRelPrime f s := by
    apply pf.irreducible.isRelPrime_iff_not_dvd.mpr
    intro d
    have a₀ := res_zero.mpr d
    apply jac_nonzero m
    rw [← tangent_res,a₀,map_zero]
  intro V i
  have : FiniteDimensional K V := FiniteDimensional.of_injective
    (Submodule.inclusion i) (Submodule.inclusion_injective i)
  obtain ⟨u,z,g⟩ := h.any pf cop ha V
  exact ⟨u,z,by exact_mod_cast g⟩

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
