import EPI.SeamRestriction

/-! The nine-point jet constraints in the tower are independent. This remains true at the last layer, before translating the first point. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image

open EPIShared.ActualAtSitesMatrix

variable [CharZero K] [IsAlgClosed K] {F : H 3 K}

open EPI.Incidence.Coble.Torsion

omit [CharZero K] [IsAlgClosed K] in
theorem rows (n : ℕ) :
    BiranII.tri ((layer n 0).1.toNat+1) = BiranII.jetLength (ordersOf (layer n 0)) + (24*n+3) := by
  have l := layer_nonneg n 0
  have c := cost_exact (layer n 0) (fun i => by
    simp [layer,systemClass]
    split <;> omega)
  have p := cost n
  rw [norm_formula,k_formula] at p
  have q := cast_tri ((layer n 0).1.toNat+1)
  rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg l] at q
  have y (d : ℤ) : (d+1)*(d+1+1) = d^2+3*d+2 := by ring
  rw [y] at q
  omega

theorem full (e : FieldOfDefinition →+* K) (n : ℕ) :
    Full (site (point e)) (layer n 0) := by
  have b := dimension e n
  rw [h0_eq (layer_nonneg ..),sections,system_dimension] at b
  have l := rows n
  apply BiranII.space_onto _ _ _ (by omega)
  rw [BiranII.planeExact,b,l]
  omega

theorem last (e : FieldOfDefinition →+* K) :
    h0 (site (point e)) (layer 11 0) = 267 ∧
    BiranII.jetLength (ordersOf (layer 11 0)) = 2079 ∧
    BiranII.tri 23 = 276 ∧ Full (site (point e)) (layer 11 0) :=
  ⟨dimension e 11,by decide +kernel,by decide +kernel,full _ _⟩

end
end EPI.Incidence.Coble.Seam
