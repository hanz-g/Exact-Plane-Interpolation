import EPI.RigidityReturn

/-! Only the actual marked-point conditions contribute to the final obstruction. An upper bound of ten forces the space of fast sections to be at most one-dimensional. -/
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
variable {q₀ : LocalData K}

theorem obstruction_onto (v : Ten → K × K) (a : Div) :
    Function.Surjective (Normal.obstruction v a) :=
  (Submodule.mkQ_surjective _).comp (local_onto v a)

theorem cokernel (o : s.sites 0 = (0,0)) (m : s.sextic ∈ sections s.sites J)
    (d : h₀ ≠ 0) :
    finrank K (Coker (shiftedSites s h₀) fast) ≤ finrank K (Defect s h₀) := by
  let D := (LinearMap.range (operator s h₀)).mkQ.comp
    (request s.sites (move h₀ s.velocity))
  apply Rigidity.compare D _ (obstruction_onto _ _)
  intro q t
  dsimp only [D] at t
  rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at t
  obtain ⟨z,k⟩ := t
  rw [LinearMap.mem_ker,obstruct_iff]
  exact return_fill o m d k

theorem fast_index (v : Ten → K × K) :
    finrank K (Coker v fast) = 9 + h0 v fast := by
  have k := coker_rank v fast (by decide)
  rw [show BiranII.tri (fast.1.toNat+1) = 2346 by decide +kernel,
    show BiranII.jetLength (ordersOf fast) = 2355 by decide +kernel] at k
  omega

end
end EPI.Incidence.Coble.Rigidity
