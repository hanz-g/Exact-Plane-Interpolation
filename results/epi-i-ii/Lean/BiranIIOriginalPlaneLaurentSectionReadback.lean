import BiranIIOriginalPlaneLaurentFractionRestrictions

/-! A chosen fraction representative gives a canonical finite Laurent readback
on each exact original monomial basic open. The representative choice is
eliminated by the actual Proj restriction/cross-multiplication theorem. -/
namespace BiranII.OriginalPlaneLaurentSectionReadback
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open EPIPaperI.CriticalOriginalProjectiveProductFractionCharts
open BiranII.PlaneLaurentFractionCode BiranII.OriginalPlaneLaurentFractionRestrictions
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (k : Type u) [CommRing k]

private theorem native_id_res {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (s : Γ(M,U)) :
    M.presheaf.map (homOfLE (le_rfl : U ≤ U)).op s = s := by
  have h : (homOfLE (le_rfl : U ≤ U)).op = 𝟙 (op U) := Subsingleton.elim _ _
  exact (congrArg (fun f : op U ⟶ op U => M.presheaf.map f s) h).trans
    (ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) s)

/-- This is a literal original regular denominator and its monomial exponent. -/
structure OriginalMonomialChart (d : ℕ) where
  v : RegularHomogeneousDenominator k d
  exponent : Fin 3 →₀ ℕ
  power_eq (N : ℕ) : v.val ^ N = monomial (N • exponent) (1 : k)

def originalLaurentSingle (i : Fin 3) : OriginalMonomialChart k 1 :=
  ⟨actual_single_denominator k i,coordinateExponent i,actual_single_denominator_pow k i⟩

def originalLaurentPair (i j : Fin 3) : OriginalMonomialChart k 2 :=
  ⟨pairDenominator k i j,coordinateExponent i + coordinateExponent j,actual_pair_denominator_pow k i j⟩

def originalLaurentTriple (i j l : Fin 3) : OriginalMonomialChart k 3 :=
  ⟨tripleDenominator k i j l,(coordinateExponent i + coordinateExponent j) + coordinateExponent l,
    actual_triple_denominator_pow k i j l⟩

structure OriginalFractionPresentation {d : ℕ} (C : OriginalMonomialChart k d) (D : ℤ)
    (s : Γ(Proj.twistingSheaf (planeGrading k) D, productOpen k C.v)) where
  N : ℕ
  n : ℕ
  degree_eq : (n : ℤ) = (N * d : ℕ) + D
  numerator : planeGrading k n
  eq_repr : s = productFraction k C.v degree_eq numerator

def chosenOriginalFraction {d : ℕ} (C : OriginalMonomialChart k d) (D : ℤ)
    (s : Γ(Proj.twistingSheaf (planeGrading k) D, productOpen k C.v)) :
    OriginalFractionPresentation k C D s := Classical.choice (by
  obtain ⟨N,n,h,F,hs⟩ := actual_product_section_exists_fraction k C.v s
  exact ⟨⟨N,n,h,F,hs⟩⟩)

def actualOriginalLaurentSection {d : ℕ} (C : OriginalMonomialChart k d) {D : ℤ}
    (s : Γ(Proj.twistingSheaf (planeGrading k) D, productOpen k C.v)) :
    (Fin 3 → ℤ) →₀ k :=
  let p := chosenOriginalFraction k C D s
  planeFractionLaurent (p.N • C.exponent) p.numerator.val

theorem actual_original_laurent_section_is_any_fraction_code
    {d : ℕ} (C : OriginalMonomialChart k d) {D : ℤ}
    (s : Γ(Proj.twistingSheaf (planeGrading k) D, productOpen k C.v))
    {N n : ℕ} (h : (n : ℤ) = (N * d : ℕ) + D) (P : planeGrading k n)
    (hs : s = productFraction k C.v h P) :
    actualOriginalLaurentSection k C s = planeFractionLaurent (N • C.exponent) P.val := by
  let p := chosenOriginalFraction k C D s
  have hEq : productFraction k C.v p.degree_eq p.numerator = productFraction k C.v h P :=
    p.eq_repr.symm.trans hs
  exact (actual_original_product_fraction_restrictions_laurent_eq_iff k C.v C.v C.v
    le_rfl le_rfl p.degree_eq h p.numerator P _ _ (C.power_eq p.N) (C.power_eq N)).mp
      (congrArg (fun t : Γ(Proj.twistingSheaf (planeGrading k) D, productOpen k C.v) =>
        (Proj.twistingSheaf (planeGrading k) D).presheaf.map
          (homOfLE (show productOpen k C.v ≤ productOpen k C.v from le_rfl)).op t) hEq)

theorem actual_original_laurent_section_restriction
    {d d' : ℕ} (C : OriginalMonomialChart k d) (C' : OriginalMonomialChart k d')
    (hC : productOpen k C'.v ≤ productOpen k C.v) {D : ℤ}
    (s : Γ(Proj.twistingSheaf (planeGrading k) D, productOpen k C.v)) :
    actualOriginalLaurentSection k C'
      ((Proj.twistingSheaf (planeGrading k) D).presheaf.map (homOfLE hC).op s) =
    actualOriginalLaurentSection k C s := by
  let M := Proj.twistingSheaf (planeGrading k) D
  let t := M.presheaf.map (homOfLE hC).op s
  let p := chosenOriginalFraction k C D s
  let q := chosenOriginalFraction k C' D t
  have hRes : M.presheaf.map (homOfLE hC).op (productFraction k C.v p.degree_eq p.numerator) = t :=
    congrArg (fun u : Γ(M,productOpen k C.v) => M.presheaf.map (homOfLE hC).op u) p.eq_repr.symm
  have hId : M.presheaf.map (homOfLE (show productOpen k C'.v ≤ productOpen k C'.v from le_rfl)).op
      (productFraction k C'.v q.degree_eq q.numerator) = t := by
    exact (native_id_res M _ _).trans q.eq_repr.symm
  exact (actual_original_product_fraction_restrictions_laurent_eq_iff k C'.v C'.v C.v
    le_rfl hC q.degree_eq p.degree_eq q.numerator p.numerator _ _
      (C'.power_eq q.N) (C.power_eq p.N)).mp (hId.trans hRes.symm)

theorem actual_original_laurent_section_injective
    {d : ℕ} (C : OriginalMonomialChart k d) (D : ℤ) :
    Function.Injective (actualOriginalLaurentSection k C (D := D)) := by
  intro s t h
  let p := chosenOriginalFraction k C D s
  let q := chosenOriginalFraction k C D t
  have hEq :=
    (actual_original_product_fraction_restrictions_laurent_eq_iff k C.v C.v C.v
      le_rfl le_rfl p.degree_eq q.degree_eq p.numerator q.numerator _ _
      (C.power_eq p.N) (C.power_eq q.N)).mpr h
  have hr : productFraction k C.v p.degree_eq p.numerator = productFraction k C.v q.degree_eq q.numerator := by
    exact (native_id_res _ _ _).symm.trans (hEq.trans (native_id_res _ _ _))
  exact p.eq_repr.trans (hr.trans q.eq_repr.symm)

end
end BiranII.OriginalPlaneLaurentSectionReadback
