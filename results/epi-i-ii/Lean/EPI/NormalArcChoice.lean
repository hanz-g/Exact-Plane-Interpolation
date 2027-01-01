import EPI.NormalArcNine

/-! A division-free choice of a balanced first jet and a velocity supported at the first node realizing it. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

variable {d m n : ℕ} {P : K × K} {Q : L × L} {U : Vec K}

variable {σ : PowerSeries K →+* L}

variable {u : Motion K} {x dx : K} {h : Function.Injective σ}
open EPIShared.ActualAtSitesMatrix Module

variable {j ℓ : R K} {F : H 3 K}

def tangent (x : Point K) : R K :=
  (2 * x 0 ^ 5) • coord K 0 + (pairs x ^ 2 * x 4 - 16 * (2 * x 0 ^ 5)) • coord K 1

theorem tangent_linear (x : Point K) : (tangent x).IsHomogeneous 1 :=
  (forms K 2 1).add_mem ((forms K 2 1).smul_mem _ (isHomogeneous_X _ _))
    ((forms K 2 1).smul_mem _ (isHomogeneous_X _ _))

theorem tangent_balanced (e : FieldOfDefinition →+* K) : Balanced (point e) (tangent (point e)) := by
  have a : atStart (tangent (point e)) = pairs (point e) ^ 2 * point e 4 := by
    simp [atStart,tangent,coord,smul_eq_C_mul]
    ring
  refine ⟨a ▸ ?_,?_⟩
  · exact mul_ne_zero (pow_ne_zero 2 (pairs_ne e)) (opens e).top
  · rw [a]
    simp [atEnd,tangent,coord,smul_eq_C_mul]
    ring

def initialLine (v : Ten → K × K) (j : R K) (u : Motion K) : R K :=
  top 1 (shift (v 0) (direction (u 0) j))

theorem velocity_choice [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) : ∃ u, FixedNine u ∧
      initialLine (site (point e)) (affine F) u = tangent (point e) := by
  have k : tangent (point e) ∈ markedIdeal (site (point e) 0) ^ 1 := by
    rw [mem_one,first_site]
    simp [tangent,coord,smul_eq_C_mul,markCoordinate]
    exact Or.inr rfl
  obtain ⟨U,b⟩ := realizes (split_polar e z 0) ((affine_sextic e z).1.order 0).1 k
  have l := lower_zero b (show 1 < 2 by decide)
  rw [map_sub,map_sub,sub_eq_zero,first_site,unshift,unshift,
    show top 1 (tangent (point e)) = _ from homogeneousComponent_eq_self (tangent_linear _)] at l
  refine ⟨Pi.single 0 U,fun i t => Pi.single_eq_of_ne t _,?_⟩
  rw [initialLine,Pi.single_eq_same,first_site,unshift]
  exact l.symm

end
end EPI.Incidence.Coble.Normal
