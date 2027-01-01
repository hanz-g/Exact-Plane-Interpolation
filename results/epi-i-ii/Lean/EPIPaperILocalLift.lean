import EPIPaperIFastOpenTest
import EPIPaperILocalRestriction

/-! A local polynomial lift of each actual section is enough. No linear choice of the lifts is required. -/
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

def Lifts (X : Actual v fast f) (D : Div) (s : Bin K) (u : TestRow fast → K)
    (q p a c : ℕ) (ρ : Coord f →ₐ[K] PowerSeries K)
    (η : PowerSeries K) (t : K) (S : Submodule K (EPI.MovingZero.Binary K)) : Prop :=
  ∀ w ∈ space X D s u q p a c a, ∃ R ∈ S,
    Binary.read η a t R = ρ (w (Fin.last a)) ∧ (R = 0 → w = 0)

variable {u}
omit [Infinite K] in
theorem Lifts.contains (h : Lifts X D s u q p a c ρ η t S) :
    (output X D s u q p a c).map (ρ.toLinearMap.comp (multiplier f s c)) ≤
      S.map (Binary.read η a t) := by
  rintro _ ⟨x,⟨w,i,d⟩,rfl⟩
  obtain ⟨R,m,z,_⟩ := h w i
  refine ⟨R,m,z.trans ?_⟩
  exact congrArg ρ d

omit [Infinite K] in
theorem Lifts.previous_zero (h : Lifts X D s u q p a c ρ η t S) (g : 0 < a)
    (j : Function.Injective ((Binary.read η a t).domRestrict S)) :
    finrank K (space X D s u q p a c (a-1)) = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
  rw [Submodule.finrank_eq_zero,← le_bot_iff]
  intro w m
  obtain ⟨R,d,l,b⟩ := h _ ((append_space X D s u q p _ c w).mpr m)
  have r : Binary.read η (n+1) t R = 0 := by simpa [appendZero] using l
  have a' : (⟨R,d⟩ : S) = 0 := j (r.trans (map_zero _).symm)
  have f₀ := b (congrArg Subtype.val a')
  change w = 0
  funext i
  simpa [appendZero] using congrFun f₀ i.castSucc

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
