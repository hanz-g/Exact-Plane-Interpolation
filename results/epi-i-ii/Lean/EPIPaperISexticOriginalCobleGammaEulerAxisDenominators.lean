import EPIPaperISexticOriginalCobleActualEulerThreePoleData
import EPIPaperISexticOriginalCobleActualGammaBinaryAxisUnits

/-! Native denominators for the three-pole Euler corrections on the
actual punctured binary charts of Γ. All three are units on the
original conductor complement, including the two axis neighborhoods. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
abbrev originalCobleGammaEulerPoleForm (i : Fin 3) : Poly K :=
  coordX K - MvPolynomial.C (originalCobleEulerPoleParameter K i) * coordZ K

theorem originalCobleGammaEulerPoleForm_homogeneous (i : Fin 3) :
    originalCobleGammaEulerPoleForm K i ∈ grade K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).sub
      (MvPolynomial.isHomogeneous_C_mul_X (originalCobleEulerPoleParameter K i) (1 : Fin 2)))

theorem originalCobleGammaEulerPoleForm_open_contains_conductor_complement (i : Fin 3) :
    Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K) ≤
      Proj.basicOpen (grade K) (originalCobleGammaEulerPoleForm K i) := by
  classical
  let f := fun j : ActualE0BranchIndex =>
    coordX K - MvPolynomial.C (originalCobleEulerAllBranchParameter K j) * coordZ K
  have hd : originalCobleGammaEulerPoleForm K i ∣ originalCobleGammaBranchPolynomialHomogeneous K :=
    Finset.dvd_prod_of_mem f (Finset.mem_univ (originalCobleEulerPoleIndex i))
  obtain ⟨a,ha⟩ := hd
  intro x hx
  let I := x.asHomogeneousIdeal.toIdeal
  change originalCobleGammaBranchPolynomialHomogeneous K ∉ I at hx
  change originalCobleGammaEulerPoleForm K i ∉ I
  intro hi
  exact hx ((congrArg (fun z : Poly K => z ∈ I)
    (ha.trans (mul_comm _ a))).mpr (I.mul_mem_left a hi))

/-- The literal physical degree-one value, on a subopen of D(X) or D(Z). -/
abbrev originalCobleGammaEulerPoleValue (k : Fin 2) (i : Fin 3)
    (V : (Proj (grade K)).Opens)
    (hV : V ≤ Proj.basicOpen (grade K) (MvPolynomial.X k)) : Γ(Proj (grade K),V) :=
  originalCobleGammaBinaryHomogeneousCoeff K k 1 (originalCobleGammaEulerPoleForm K i)
    (originalCobleGammaEulerPoleForm_homogeneous K i) V hV

theorem originalCobleGammaEulerPoleValue_isUnit (k : Fin 2) (i : Fin 3)
    (V : (Proj (grade K)).Opens)
    (hV : V ≤ Proj.basicOpen (grade K) (MvPolynomial.X k))
    (hP : V ≤ Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K)) :
    IsUnit (originalCobleGammaEulerPoleValue K k i V hV) :=
  originalCobleGammaBinaryHomogeneousCoeff_isUnit K k 1 (originalCobleGammaEulerPoleForm K i)
    (originalCobleGammaEulerPoleForm_homogeneous K i) V hV
    (hP.trans (originalCobleGammaEulerPoleForm_open_contains_conductor_complement K i))

theorem originalCobleGammaEulerThreePole_axis_denominator_isUnit (k : Fin 2)
    (V : (Proj (grade K)).Opens)
    (hV : V ≤ Proj.basicOpen (grade K) (MvPolynomial.X k))
    (hP : V ≤ Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K)) :
    IsUnit (originalCobleGammaEulerPoleValue K k 0 V hV *
      originalCobleGammaEulerPoleValue K k 1 V hV * originalCobleGammaEulerPoleValue K k 2 V hV) :=
  ((originalCobleGammaEulerPoleValue_isUnit K k 0 V hV hP).mul
    (originalCobleGammaEulerPoleValue_isUnit K k 1 V hV hP)).mul
      (originalCobleGammaEulerPoleValue_isUnit K k 2 V hV hP)

end EPIPaperISexticProj.E0AlgebraicSpecialization
