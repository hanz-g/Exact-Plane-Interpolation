import EPI.RigidityTargets

/-! The assembly sends any solution with the last row prescription to the requested degree-67 jets, up to multiplication by the eleventh power of the parameter. -/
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

def shiftedSites (s : Data K) (h : K) :=
  Function.update s.sites 0 (move h s.velocity)

set_option maxRecDepth 4096 in
theorem return_jets (o : s.sites 0 = (0,0)) (m : s.sextic ∈ sections s.sites J)
    (t : operator s h₀ z = request s.sites (move h₀ s.velocity) q₀) :
    Fill (shiftedSites s h₀) fast (h₀^11 • q₀) := by
  have a (i) : s.sextic ∈ markedIdeal (s.sites i) ^ 2 := (mem_sections.mp m).2 i
  refine ⟨assemble s.sextic h₀ (stack z),?_,fun i => ?_⟩
  · rw [mem_restrictTotalDegree]
    exact stack_degree (m:=11) (mem_sections.mp m).1 (degrees z)
  rw [Pi.smul_apply,shiftedSites]
  by_cases l : i = 0
  · subst i
    rw [Function.update_self]
    have b := a 0
    rw [o] at b
    have k := local_form (a:=23) b (fun i => 1+2*i) h₀ (request_near t)
      (by intro i;have := BiranII.rev_total i;omega)
    have e : (freeze s z).aux 0 = 0 :=
      (short_inflate (fun i => z (.inr (.inr i))) 0).resolve_right (by simp [Seam.sizes])
    have d : shift (move h₀ s.velocity) (assemble s.sextic h₀ (stack z)) =
        assemble s.sextic h₀ ((freeze s z).rows h₀) := assemble_shift (freeze s z) _ e
    rw [marked_iff,unshift,← d] at k
    rw [marked_iff,map_sub,smul_eq_C_mul,map_mul,shift_C,← smul_eq_C_mul]
    exact k
  rw [Function.update_of_ne l]
  have r : ordersOf fast i = 21 := by
    rw [← fast_layer]
    simp [Seam.layer,systemClass,ordersOf,l]
  rw [r]
  have b := request_old t l
  have k := local_form (a:=21) (w:=stack z) (q:=q₀ i) (a i) (fun i => 2*i-1) h₀ b
    (by intro i;have := BiranII.rev_total i;omega)
  exact k

theorem return_fill (o : s.sites 0 = (0,0)) (m : s.sextic ∈ sections s.sites J)
    (d : h₀ ≠ 0) (t : operator s h₀ z = request s.sites (move h₀ s.velocity) q₀) :
    Fill (shiftedSites s h₀) fast q₀ := by
  have k := obstruct_iff.mpr (return_jets o m t)
  rw [map_smul,smul_eq_zero] at k
  exact obstruct_iff.mp (k.resolve_left (pow_ne_zero _ d))

end
end EPI.Incidence.Coble.Rigidity
