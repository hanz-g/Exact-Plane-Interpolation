import EPIPaperILocalLift

/-! The auxiliary data are locally chosen spaces of polynomials. The fixed pole envelope need not equal any individual image. -/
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

def BinaryAt (X : Actual v fast f) (D : Div) (s : Bin K) (q p a c e : ℕ)
    (ρ : Coord f →ₐ[K] PowerSeries K) : Prop :=
  ∃ B : Submodule K (Polynomial K), FiniteDimensional K B ∧ finrank K B + e ≤ a ∧
    ∀ᶠ y in cofinite,
      ∃ (η : PowerSeries K) (S : Submodule K (EPI.MovingZero.Binary K)),
        constantCoeff η = y ∧ FiniteDimensional K S ∧ Binary.Polar η S B ∧
        ∀ᶠ t in cofinite, ∃ u : TestRow fast → K, Lifts X D s u q p a c ρ η t S

theorem BinaryAt.choose [CharZero K] (h : BinaryAt X D s q p a c e ρ)
    (cop : IsRelPrime f s) (ha : 0 < a) (inj : Function.Injective ρ)
    (j : let V := U.map (multiplier f s c)
         min (finrank K V) e ≤ finrank K (V.map (sectionJets ρ e))) :
    ∃ u : TestRow fast → K, finrank K (space X D s u q p a c (a-1)) = 0 ∧
      min (finrank K U) e ≤ finrank K (U.map (output X D s u q p a c).mkQ) := by
  obtain ⟨B,fd,b,o⟩ := h
  obtain ⟨y,l,η,S,rfl,d,pol,m⟩ := ((ordinary_cofinite B).and o).exists
  let V := U.map (multiplier f s c)
  let W := V.map ρ.toLinearMap
  have i : Function.Injective ρ.toLinearMap := inj
  have v : min (finrank K W) e ≤ finrank K (W.map ((Binary.frame η a S).jets e)) := by
    rw [show W = V.map ρ.toLinearMap from rfl,local_jets,faithful_rank i]
    exact j
  obtain ⟨t,⟨z,w⟩,u,x⟩ := ((pol.generic b l W v).and m).exists
  have a₀ := multiplier_injective cop c
  have ip : Function.Injective (ρ.toLinearMap.comp (multiplier f s c)) :=
    fun _ _ d => a₀ (i d)
  have r := faithful_quotient ip U _ _ x.contains
  rw [Submodule.map_comp] at r
  have g := w.trans r
  rw [show W = V.map ρ.toLinearMap from rfl,faithful_rank i,
    show V = U.map (multiplier f s c) from rfl,faithful_rank a₀] at g
  exact ⟨u,x.previous_zero ha z,g⟩

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
