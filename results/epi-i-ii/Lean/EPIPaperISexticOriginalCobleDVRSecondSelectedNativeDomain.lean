import EPIPaperISexticOriginalCobleDVRSelectedReesOpening

/-! The actual relative selected localization is a domain, and the actual
base parameter does not vanish there. No property of the old residue
curve is used here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open BiranII HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "R" => PowerSeries K
local notation "A" => Plane K
local notation "J" => center (originalCobleDVRMarkedArc K v)
local notation "T" => reesAlgebra J
local notation "G" => reesAlgebra.grade J
local notation "d" t:arg s:arg => originalCobleDVRSelectedReesDenominator K v t s

private theorem actualRelativeReesScalar_injective :
    Function.Injective (algebraMap A T) := by
  intro x y h
  apply Polynomial.C_injective
  exact congrArg (fun z : T => z.val) h

theorem originalCobleDVRSelectedReesDenominator_ne_zero
    (t : actualReesIndex J) (s : A) (hs : s ≠ 0) : d t s ≠ 0 := by
  have hS : algebraMap A T s ≠ 0 := fun h =>
    hs (actualRelativeReesScalar_injective K v (h.trans (map_zero _).symm))
  have ht : actualReesMonomial J t ≠ 0 := by
    intro h
    have hh : Polynomial.monomial 1 t.val = (0 : Polynomial A) :=
      congrArg (fun x : T => x.val) h
    exact t.property.2 ((Polynomial.monomial_eq_zero_iff t.val 1).mp hh)
  change algebraMap A T s * actualReesMonomial J t ≠ 0
  exact mul_ne_zero hS ht

theorem originalCobleDVRSelectedNativeChart_domain_tau
    (t : actualReesIndex J) (s : A) (hs : s ≠ 0) :
    IsDomain (HomogeneousLocalization.Away G (d t s)) ∧
      Function.Injective (originalCobleDVRSelectedChartCoeff K v t s) ∧
      originalCobleDVRSelectedChartCoeff K v t s (PowerSeries.X : R) ≠ 0 := by
  let D := d t s
  let B := HomogeneousLocalization.Away G D
  let L := Localization.Away D
  have hD : D ≠ 0 := originalCobleDVRSelectedReesDenominator_ne_zero K v t s hs
  let _ : IsDomain L := Localization.Away.isDomain hD
  let valRing : B →+* L :=
    { toFun := fun z => z.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := HomogeneousLocalization.val_mul
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := HomogeneousLocalization.val_add }
  have hBL : Function.Injective valRing := by
    intro x y h
    exact HomogeneousLocalization.val_injective (𝒜 := G) (Submonoid.powers D) h
  have hDom : IsDomain B := Function.Injective.isDomain valRing hBL
  have hiL : Function.Injective (algebraMap T L) :=
    IsLocalization.injective (S := L) (powers_le_nonZeroDivisors_of_noZeroDivisors hD)
  have hBase : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A T L]
    exact hiL.comp (actualRelativeReesScalar_injective K v)
  have hiB : Function.Injective (originalCobleDVRReesAwayCoeff K v D) := by
    intro x y h
    have hxy := congrArg (fun b : B => b.val) h
    exact hBase ((HomogeneousLocalization.val_algebraMap G (Submonoid.powers D) x).symm.trans
      (hxy.trans (HomogeneousLocalization.val_algebraMap G (Submonoid.powers D) y)))
  have hi : Function.Injective (originalCobleDVRSelectedChartCoeff K v t s) :=
    hiB.comp (MvPolynomial.C_injective (Fin 2) R)
  exact ⟨hDom,hi,fun h => PowerSeries.X_ne_zero (hi (h.trans (map_zero _).symm))⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
