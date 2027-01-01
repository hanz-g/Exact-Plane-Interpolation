import EPIPaperISexticOriginalCobleDVRFirstExceptionalPowerAtlas
import EPIPaperISexticOriginalCobleDVRSecondSelectedSections

/-! On the original moving conductor monomial chart the first exceptional
generator is the literal coefficient of the chosen index itself. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.IdealSheafData
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIPaperI.CobleSecondBlowupChart
open EPIOneMarkedRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev B (t : actualReesIndex (J K v)) := actualReesChart (J K v) t
private abbrev T (t : actualReesIndex (J K v)) := Spec (CommRingCat.of (B K v t))
private abbrev a (t : actualReesIndex (J K v)) := ambientNativeChartArrow (J K v) t
private abbrev b := originalCobleDVRFirstLeft K v

abbrev originalCobleDVRCanonicalMonomialChart (t : actualReesIndex (J K v)) :=
  a K v t ≫ b K v

abbrev originalCobleDVRCanonicalMonomialRadius (t : actualReesIndex (J K v)) : Γ(T K v t,⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (B K v t))).inv (algebraMap (Plane K) (B K v t) t.val)

theorem originalCobleDVRCanonicalMonomialChart_first_exceptional
    (t : actualReesIndex (J K v)) :
    (originalCobleDVRFirstMarkedExceptionalIdeal K v).comap
        (originalCobleDVRCanonicalMonomialChart K v t) =
      ofIdealTop (Ideal.span (Set.singleton (originalCobleDVRCanonicalMonomialRadius K v t))) := by
  let I := J K v
  let e := a K v t
  let j := b K v
  let L := originalCobleDVRFirstMarkedExceptionalIdeal K v
  let M := nativeExceptionalIdealSheaf I
  let κ := (Scheme.ΓSpecIso (CommRingCat.of (B K v t))).inv.hom
  let u : B K v t := algebraMap (Plane K) (B K v t) t.val
  have h₀ : L.comap (e ≫ j) = M.comap e :=
    (comap_comp L e j).trans
      (congrArg (fun D => D.comap e) (originalCobleDVRFirstMarkedExceptionalIdeal_left K v))
  have h₁ : M.comap e = ofIdealTop ((nativeChartPowerIdeal I t 1).map κ) :=
    (congrArg (fun D => D.comap e) (pow_one M)).symm.trans
      (nativeExceptionalIdealPowerSheaf_chart I t 1)
  have hP : nativeChartPowerIdeal I t 1 = Ideal.span (Set.singleton u) :=
    (actualReesChart_power_principal I t 1).trans
      (congrArg (fun z : B K v t => Ideal.span (Set.singleton z)) (pow_one u))
  have hS : κ '' Set.singleton u = Set.singleton (κ u) := Set.image_singleton
  have h₂ : (nativeChartPowerIdeal I t 1).map κ = Ideal.span (Set.singleton (κ u)) :=
    (congrArg (fun P : Ideal (B K v t) => P.map κ) hP).trans
      ((Ideal.map_span κ (Set.singleton u)).trans (congrArg Ideal.span hS))
  exact h₀.trans (h₁.trans (congrArg ofIdealTop h₂))

attribute [local instance] originalCobleDVRSelectedFirstLeft_openImmersion

theorem originalCobleDVRCanonicalMonomialChart_opensRange
    (t : actualReesIndex (J K v)) :
    let _ : IsOpenImmersion (originalCobleDVRCanonicalMonomialChart K v t) :=
      IsOpenImmersion.comp (a K v t) (b K v)
    (originalCobleDVRCanonicalMonomialChart K v t).opensRange =
      (originalCobleDVRSelectedGluedAffineOpen K v t (1 : Plane K)).val := by
  let x := actualReesMonomial (J K v) t
  have hx : (a K v t).opensRange = Proj.basicOpen (reesAlgebra.grade (J K v)) x :=
    Proj.opensRange_awayι (reesAlgebra.grade (J K v)) x
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one
  have hd : originalCobleDVRSelectedReesDenominator K v t (1 : Plane K) = x := by
    change algebraMap (Plane K) (reesAlgebra (J K v)) 1 * x = x
    rw [map_one,one_mul]
  exact (Scheme.Hom.opensRange_comp (a K v t) (b K v)).trans
    (congrArg (fun U => b K v ''ᵁ U) (hx.trans
      (congrArg (Proj.basicOpen (reesAlgebra.grade (J K v))) hd.symm)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
