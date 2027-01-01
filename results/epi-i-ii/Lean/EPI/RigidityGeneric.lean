import EPI.RigidityRank

/-! Rank cannot drop after passage to the geometric generic point of the smoothing arc. -/
namespace EPI.Incidence.Coble.Rigidity
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {z z' : Cols → K}
abbrev Defect (s : Data K) (h : K) :=
  (Targets → K) ⧸ LinearMap.range (operator s h)

theorem monotone (a : Function.Injective σ) (t : Solution s y) (b : Bounded s) :
    finrank K (LinearMap.range (operator s 0)) ≤
    finrank L (LinearMap.range (operator (generic σ y) (σ PowerSeries.X))) := by
  apply rank_specializes (seriesPlace a) _ _ (system (decode y) PowerSeries.X)
  · intro z
    change PowerSeries.constantCoeff ∘ _ = system _ _ _
    rw [system_map,decode_map,t.center,b.recover,PowerSeries.constantCoeff_X]
    rfl
  intro z
  change σ ∘ _ = system _ _ _
  rw [system_map,decode_map]
  rfl

theorem defect_bound [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (v : s.sites = site (point e)) (b : s.sextic = affine F)
    (a : Aligned (point e) (direction s.velocity s.sextic))
    (q : Function.Injective σ) (t : Solution s y) (h : Bounded s) :
    finrank L (Defect (generic σ y) (σ PowerSeries.X)) ≤ 10 := by
  have p := (special_rank e l v b a).trans (monotone q t h)
  have d := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (operator (generic σ y) (σ PowerSeries.X)))
  rw [finrank_pi,num_targets] at d
  unfold Defect
  omega

end
end EPI.Incidence.Coble.Rigidity
