import EPIPaperISexticOriginalCobleDVRSecondActualEiWeightedChart

/-! The chosen actual residue quotient-to-section map commutes with
restriction to any genuine smaller original weighted affine chart.
In particular the local coefficient is read in the same O_{E_i}
on overlaps, with the original old and exceptional arrows. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedActualCoefficientClasses
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K v
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i

abbrev originalCobleActualEiWeightedChartOpen (i : Fin 10) (r : C K v i) : (E K i).Opens :=
  p K i ⁻¹ᵁ (j K v ⁻¹ᵁ r.A.val)

def originalCobleActualEiWeightedChartOpenHom (i : Fin 10) (r s : C K v i)
    (h : r.A.val ≤ s.A.val) :
    originalCobleActualEiWeightedChartOpen K v i r ⟶ originalCobleActualEiWeightedChartOpen K v i s :=
  (Opens.map (p K i).base).map ((Opens.map (j K v).base).map (homOfLE h))

theorem original_coble_actual_Ei_residue_restrict (i : Fin 10) (r s : C K v i)
    (h : r.A.val ≤ s.A.val) (a : Γ(Y K v,s.A.val)) :
    r.residue (Ideal.Quotient.mk (pairIdeal r.radius r.oldEquation)
      ((Y K v).presheaf.map (homOfLE h).op a)) =
      (E K i).presheaf.map (originalCobleActualEiWeightedChartOpenHom K v i r s h).op
        (s.residue (Ideal.Quotient.mk (pairIdeal s.radius s.oldEquation) a)) := by
  let u : r.A.val ⟶ s.A.val := homOfLE h
  let b := (Opens.map (j K v).base).map u
  let c := (Opens.map (p K i).base).map b
  have h₀ : (j K v).app r.A.val ((Y K v).presheaf.map u.op a) =
      (S K).presheaf.map b.op ((j K v).app s.A.val a) :=
    ConcreteCategory.congr_hom ((j K v).naturality u.op) a
  have h₁ : (p K i).app (j K v ⁻¹ᵁ r.A.val)
        ((S K).presheaf.map b.op ((j K v).app s.A.val a)) =
      (E K i).presheaf.map c.op ((p K i).app (j K v ⁻¹ᵁ s.A.val) ((j K v).app s.A.val a)) :=
    ConcreteCategory.congr_hom ((p K i).naturality b.op) ((j K v).app s.A.val a)
  exact (r.residue_on_coeff _).trans
    ((congrArg ((p K i).app (j K v ⁻¹ᵁ r.A.val)) h₀).trans
      (h₁.trans (congrArg ((E K i).presheaf.map c.op) (s.residue_on_coeff a).symm)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
