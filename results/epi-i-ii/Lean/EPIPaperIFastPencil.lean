import EPIPaperIFastOneFrame

/-! The pole system and the family of readings are fixed before the binary direction is chosen. They do not refer to the prescribed subspace. -/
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

variable {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {L : EPI.MovingZero.Frame K N (Coord f) a}

variable {X D} {e : ℕ} {ρ : Coord f →ₐ[K] PowerSeries K}
    {U : Submodule K (Coord f)} [FiniteDimensional K U]

def PencilAt (X : Actual v fast f) (D : Div) (s : Bin K) (q p a c e : ℕ)
    (ρ : Coord f →ₐ[K] PowerSeries K) : Prop :=
  ∃ B : Submodule K (Polynomial K), FiniteDimensional K B ∧ finrank K B + e ≤ a ∧
    ∀ᶠ y in cofinite,
      ∃ (n : ℕ) (F : EPI.MovingZero.Frame K (Fin n → K) (Coord f) a)
        (π : ker (F.π 0) →ₗ[K] Polynomial K),
        F.series = ρ.toLinearMap ∧ range π = B ∧ Function.Injective π ∧
        F.SymbolAt π y a ∧ Reads X D s q p a c F

theorem PencilAt.choose [CharZero K] (m : PencilAt X D s q p a c e ρ)
    (cop : IsRelPrime f s) (ha : 0 < a)
    (r : min (finrank K U) e ≤ finrank K (U.map (sectionJets ρ e))) :
    ∃ u : TestRow fast → K, finrank K (space X D s u q p a c (a-1)) = 0 ∧
      min (finrank K U) e ≤ finrank K (U.map (output X D s u q p a c).mkQ) := by
  obtain ⟨B,fd,h,g⟩ := m
  obtain ⟨y,b,n,F,π,w,rfl,i,d,l⟩ := ((ordinary_cofinite B).and g).exists
  have z : F.jets e = sectionJets ρ e := by
    simp only [EPI.MovingZero.Frame.jets,EPI.MovingZero.Frame.read,w,sectionJets,readTo]
  rw [← z] at r
  exact (l.reaches cop ha).choose b d i h r

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
