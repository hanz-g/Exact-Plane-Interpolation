import Mathlib.Algebra.MvPolynomial.Rename
import EPIPaperIActualPlaneChartZeroHomogeneousFraction

/-! Dehomogenization at the original X₁ through the actual degree-preserving
swap of X₀ and X₁, reusing the checked X₀ homogeneous-fraction readback. -/
open HomogeneousLocalization

namespace EPIPaperI.ActualPlaneChartOne

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.Fractions

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

def swap01 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) (1 : Fin 3)

def swapGraded : grade K →+*ᵍ grade K where
  toRingHom := (MvPolynomial.rename swap01).toRingHom
  map_mem := by
    intro d F hF
    exact (MvPolynomial.mem_homogeneousSubmodule d _).2
      ((MvPolynomial.mem_homogeneousSubmodule d F).1 hF).rename_isHomogeneous

abbrev originalX₁ : Poly₃ K := MvPolynomial.X (1 : Fin 3)
abbrev chartRing₁ := Away (grade K) (originalX₁ K)

theorem originalX₁_mem : originalX₁ K ∈ grade K (1 : ℕ) :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X K 1)

theorem swapGraded_X₁ : swapGraded K (originalX₁ K) = (MvPolynomial.X (0 : Fin 3) : Poly₃ K) :=
  (MvPolynomial.rename_X swap01 (1 : Fin 3)).trans
    (congrArg (fun j : Fin 3 => (MvPolynomial.X j : Poly₃ K)) (Equiv.swap_apply_right 0 1))

/-- Functorial coordinate transport between the two actual degree-zero localizations. -/
def swapAway : chartRing₁ K →+* chartRing K :=
  (Away.equivOfEq (grade K) (swapGraded_X₁ K)).toAlgHom.toRingHom.comp
    (Away.map (swapGraded K) (originalX₁ K))

private theorem mem_nsmul_one (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) :
    F ∈ grade K (d • (1 : ℕ)) := by
  simpa only [Nat.nsmul_eq_mul, mul_one] using hF

def homogeneousFraction₁ (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) : chartRing₁ K :=
  Away.mk (grade K) (originalX₁_mem K) d F (mem_nsmul_one K d F hF)

theorem swapAway_homogeneousFraction₁ (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) :
    swapAway K (homogeneousFraction₁ K d F hF) =
      homogeneousFraction K d (swapGraded K F) ((swapGraded K).map_mem hF) := by
  let H : swapGraded K (originalX₁ K) = (MvPolynomial.X (0 : Fin 3) : Poly₃ K) :=
    swapGraded_X₁ K
  let hNum := (swapGraded K).map_mem (mem_nsmul_one K d F hF)
  let hDen := (swapGraded K).map_mem (originalX₁_mem K)
  have hMap :
      Away.map (swapGraded K) (originalX₁ K) (homogeneousFraction₁ K d F hF) =
        Away.mk (grade K) hDen d (swapGraded K F) hNum :=
    Away.map_mk (swapGraded K) (originalX₁ K) (originalX₁_mem K) d F (mem_nsmul_one K d F hF)
  have hTransport :
      Away.equivOfEq (grade K) H (Away.mk (grade K) hDen d (swapGraded K F) hNum) =
        homogeneousFraction K d (swapGraded K F) ((swapGraded K).map_mem hF) :=
    Away.equivOfEq_mk (𝒜 := grade K) H hDen d hNum
  exact (congrArg (fun z : Away (grade K) (swapGraded K (originalX₁ K)) =>
    Away.equivOfEq (grade K) H z) hMap).trans hTransport

private def x₀Values : Fin 3 → Poly₂ K :=
  Fin.cases (1 : Poly₂ K) (fun j : Fin 2 => MvPolynomial.X j)

/-- The original ordered coordinates on D₊(X₁): (u,1,v). -/
def x₁Values : Fin 3 → Poly₂ K :=
  Fin.cases (MvPolynomial.X (0 : Fin 2))
    (Fin.cases (1 : Poly₂ K) (fun _ : Fin 1 => MvPolynomial.X (1 : Fin 2)))

private theorem x₀Values_comp_swap : (x₀Values K) ∘ swap01 = x₁Values K := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact congrArg (x₀Values K) (Equiv.swap_apply_left (0 : Fin 3) (1 : Fin 3))
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact congrArg (x₀Values K) (Equiv.swap_apply_right (0 : Fin 3) (1 : Fin 3))
    · have hi : i = (0 : Fin 1) := Fin.eq_zero i
      subst i
      exact congrArg (x₀Values K)
        (Equiv.swap_apply_of_ne_of_ne (a := (0 : Fin 3)) (b := (1 : Fin 3))
          (x := (2 : Fin 3)) (by decide) (by decide))

def evaluation₁ : Poly₃ K →+* Poly₂ K := MvPolynomial.eval₂Hom MvPolynomial.C (x₁Values K)

theorem coordinateEvaluation_swapGraded (F : Poly₃ K) :
    coordinateEvaluation K (swapGraded K F) = evaluation₁ K F :=
  (MvPolynomial.eval₂Hom_rename (MvPolynomial.C : K →+* Poly₂ K) swap01 (x₀Values K) F).trans
    (congrArg (fun g : Fin 3 → Poly₂ K => MvPolynomial.eval₂Hom MvPolynomial.C g F)
      (x₀Values_comp_swap K))

def dehomogenize₁ : chartRing₁ K →+* Poly₂ K := (dehomogenize K).comp (swapAway K)

theorem dehomogenize₁_homogeneousFraction₁ (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) :
    dehomogenize₁ K (homogeneousFraction₁ K d F hF) = evaluation₁ K F :=
  (congrArg (fun z : chartRing K => dehomogenize K z) (swapAway_homogeneousFraction₁ K d F hF)).trans
    ((dehomogenize_homogeneousFraction K d (swapGraded K F) ((swapGraded K).map_mem hF)).trans
      (coordinateEvaluation_swapGraded K F))

end
end EPIPaperI.ActualPlaneChartOne
