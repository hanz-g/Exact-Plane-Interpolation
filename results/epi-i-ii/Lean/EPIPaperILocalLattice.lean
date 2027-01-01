import EPIPaperILocalEnvelope
import EPIPaperILocalDivision

/-! Two local tests with a common pole space and no transversality hypothesis. The top space can be any submodule of the series-polynomial ring. -/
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

def AtPole (X : Actual v fast f) (D : Div) (s : Bin K) (q p a c e : ℕ)
    (ρ : Coord f →ₐ[K] PowerSeries K) : Prop :=
  ∃ Z : PolySpace K, FiniteDimensional K Z ∧ finrank K Z + e ≤ a ∧
    Binary.divide Z (Polynomial.C PowerSeries.X) = ⊥ ∧
    ∀ᶠ y in cofinite, ∃ (η : PowerSeries K) (S : PolySpace K), constantCoeff η = y ∧
      Binary.divide S (Polynomial.X-Polynomial.C η) ≤ Z ∧
      Covers X D s q p a c ρ η S

omit [Infinite K] in
theorem AtPole.binary (h : AtPole X D s q p a c e ρ) (i : Function.Injective ρ) :
    BinaryAt X D s q p a c e ρ := by
  obtain ⟨Z,fd,b,d,o⟩ := h
  refine ⟨Z.map Binary.evaluate,inferInstance,?_,?_⟩
  · rwa [((Binary.regular_iff Z).mp d).no_loss]
  filter_upwards [o] with y j
  obtain ⟨η,S,rfl,l,u⟩ := j
  obtain ⟨M,v,w,x⟩ := u.finite i
  exact ⟨η,M,rfl,w,Binary.distinction η Z M d ((Binary.divide_mono S v _).trans l),x⟩

def PoleTests (X : Actual v fast f) (D : Div) (s : Bin K) (q p a c e : ℕ) : Prop :=
  ∀ b : Coord f, b ≠ 0 → ∃ ρ : Coord f →ₐ[K] PowerSeries K,
    IntegralArc (tangentMap f) ρ ∧ constantCoeff (ρ b) ≠ 0 ∧ AtPole X D s q p a c e ρ

omit [Infinite K] in
theorem PoleTests.binary (m : PoleTests X D s q p a c e) : DenseBinary X D s q p a c e := by
  intro b d
  obtain ⟨ρ,g,z,y⟩ := m b d
  exact ⟨ρ,g,z,y.binary g.faithful⟩

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
