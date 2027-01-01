import EPI.CuspBoundary
import EPI.CobleClassified

/-! The primitive ray F, its two neighbours and the ninefold relaxation of F−K. The old section of F−K is unique, and every special section of F+K lifts. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

open EPI.Leading
variable {r : ℕ}

open EPI.Incidence.Coble.Torsion
variable {e : FieldOfDefinition →+* K}

def ray := systemClass 15 9 4
def partner := systemClass 18 10 5
def relaxed := systemClass 18 9 5
def slow := systemClass 6 1 2

theorem primitive : Primitive ray := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,entryMap 0 - (2:ℕ) • entryMap 1,?_⟩
  · simp [norm_formula,ray,systemClass,Fin.sum_univ_succ]
  · simp [k_formula,ray,systemClass,Fin.sum_univ_succ]
  · rw [AddMonoidHom.sub_apply,AddMonoidHom.smul_apply]
    rfl

theorem plus : ray + canonical = neighbour := by
  ext i
  · rfl
  · by_cases h : i = 0 <;> simp [ray,systemClass,neighbour,canonical,h]

theorem minus : ray - canonical = partner := by
  ext i
  · rfl
  · by_cases h : i = 0 <;> simp [ray,systemClass,partner,canonical,h]

theorem peel : partner - J = neighbour := by
  ext i
  · rfl
  · by_cases h : i = 0 <;> simp [partner,systemClass,neighbour,J,h]

theorem widen : slow + neighbour = relaxed := by
  ext i
  · rfl
  · by_cases h : i = 0 <;> simp [slow,systemClass,neighbour,relaxed,h]

theorem sizes : BiranII.jetLength (ordersOf neighbour) = 90 ∧
    BiranII.jetLength (ordersOf partner) = 190 := by
  simp [BiranII.jetLength,ordersOf,neighbour,partner,systemClass,Fin.sum_univ_succ,BiranII.tri]

variable [CharZero K] [IsAlgClosed K]

theorem old_one (e : FieldOfDefinition →+* K) :
    h0 (site (point e)) neighbour = 1 := by
  rw [← plus]
  exact primitive.adjacent_one (sample_bound e) (sites_injective e)

theorem partner_one (e : FieldOfDefinition →+* K) :
    h0 (site (point e)) partner = 1 := by
  obtain ⟨_,t,z⟩ := marked_equation e
  have r : pair partner J < 0 := by simp [pair,partner,systemClass,J,Fin.sum_univ_succ]
  rw [t.fixed (sites_injective e) z r,peel,old_one e]

theorem old_full (e : FieldOfDefinition →+* K) : Full (site (point e)) neighbour := by
  have t := old_one e
  rw [h0_eq (show 0 ≤ neighbour.1 by decide),sections,system_dimension] at t
  refine BiranII.space_onto _ _ _ (by rw [sizes.1]; decide +kernel) ?_
  rw [BiranII.planeExact,t,sizes.1]
  decide +kernel

end
end EPI.Incidence.Coble.Cusp
