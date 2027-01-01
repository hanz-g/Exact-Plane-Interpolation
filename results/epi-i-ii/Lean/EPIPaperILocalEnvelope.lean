import EPIPaperILocalDense
import EPIPaperILocalBounded

/-! The auxiliary lattice can be infinite dimensional. The degree bounds of the actual sections already give a finite carrier for the moved family. -/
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

abbrev SeriesSpace (K : Type*) [Field K] := Submodule K (PowerSeries K)
abbrev PolySpace (K : Type*) [Field K] := Submodule K (EPI.MovingZero.Binary K)

def Covers (X : Actual v fast f) (D : Div) (s : Bin K) (q p a c : ℕ)
    (ρ : Coord f →ₐ[K] PowerSeries K) (η : PowerSeries K) (S : PolySpace K) : Prop :=
  ∃ G : SeriesSpace K, G.FG ∧ ∀ᶠ t in cofinite,
    ∃ (u : TestRow fast → K) (d h : PowerSeries K), d ∈ G ∧ d ≠ 0 ∧ h ∈ G ∧
      ∀ w ∈ space X D s u q p a c a,
        Binary.tensor (Binary.first η t d) (Binary.second η t h) a (ρ ∘ w) ∈ S

omit [Infinite K] in
theorem Covers.finite (z : Covers X D s q p a c ρ η S) (inj : Function.Injective ρ) :
    ∃ M : PolySpace K, M ≤ S ∧ FiniteDimensional K M ∧
      ∀ᶠ t in cofinite, ∃ u : TestRow fast → K, Lifts X D s u q p a c ρ η t M := by
  obtain ⟨G,g,y⟩ := z
  obtain ⟨V,v,j⟩ := Binary.columns_carrier η G g
  obtain ⟨L,fd,r⟩ := Binary.carrier ρ (boundedFamily f D.1.toNat f.totalDegree a) v
  refine ⟨S ⊓ L,inf_le_left,by infer_instance,?_⟩
  filter_upwards [y,Filter.eventually_cofinite_ne (0:K)] with t m nt
  obtain ⟨u,d,h,gd,nd,gh,x⟩ := m
  obtain ⟨i₁,i₂⟩ := j t d h gd gh
  refine ⟨u,?_⟩
  intro w hw
  have col := Binary.columns η t d h nt nd
  refine ⟨_,⟨x w hw,r _ i₁ _ i₂ w hw.1.1⟩,col.highest _ _,?_⟩
  intro e
  have a₀ := col.detect _ e
  funext i
  exact inj ((congrFun a₀ i).trans (map_zero ρ).symm)

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
