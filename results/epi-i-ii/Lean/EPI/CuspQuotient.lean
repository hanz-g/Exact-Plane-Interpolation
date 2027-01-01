import EPI.CuspEnds

/-! The quadratic pencil from the incidence produces exactly the endpoint relation after removing the eighteen finite branches. The computation includes the full binary equation at infinity. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

def branchForm (a : K) : H 2 K := MvPolynomial.X 0 - C a * MvPolynomial.X 1

def finite (x : Point K) : H 2 K :=
  ∏ i : Fin 9, branchForm (contact x (node i).1) * branchForm (contact x (node i).2)

def denominator (x : Point K) := axis K ^ 8 * finite x ^ 3

def quadratic (a b : K) : H 2 K :=
  C a * axis K + C b * (MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 1 ^ 2)

theorem quadratic_value (a b : K) (u : Fin 2 → K) :
    eval u (quadratic a b) = a * pencil u 1 + b * pencil u 0 := by
  simp [quadratic,axis,pencil,map_ofNat,pow_two,mul_assoc]

theorem endpoints_finite (x : Point K) :
    eval ![0,1] (finite x) = pairs x ∧ eval ![1,0] (finite x) = 1 := by
  simp [finite,pairs,branchForm]

theorem matched_ends (x : Point K) (a b : K) :
    discrepancy x (finite x ^ 3 * quadratic a b) = 0 := by
  have r := endpoints_finite x
  simp [discrepancy,quadratic,axis,r.1,r.2,map_ofNat,factor]
  ring

theorem axis_nonzero (K : Type*) [Field K] : axis K ≠ 0 :=
  mul_ne_zero (X_ne_zero _) (X_ne_zero _)

theorem no_match (e : FieldOfDefinition →+* K) (h : F.IsHomogeneous 12)
    (m : affine F ∈ sections (site (point e)) neighbour) (y : affine F ≠ 0)
    (a b : K) : pull (point e) F ≠ denominator (point e) * quadratic a b := by
  intro l
  rw [pull_remainder h m,denominator,mul_assoc] at l
  have t := mul_left_cancel₀ (pow_ne_zero 8 (axis_nonzero K)) l
  exact discrepancy_ne e m y (by rw [t,matched_ends])

theorem matching_zero (e : FieldOfDefinition →+* K) (h : F.IsHomogeneous 12)
    (m : affine F ∈ sections (site (point e)) neighbour) {a b : K}
    (t : pull (point e) F = denominator (point e) * quadratic a b) : F = 0 := by
  have q : affine F = 0 := by_contra fun y => no_match e h m y a b t
  exact affine_unique h (isHomogeneous_zero ..) (q.trans (map_zero _).symm)

end
end EPI.Incidence.Coble.Cusp
