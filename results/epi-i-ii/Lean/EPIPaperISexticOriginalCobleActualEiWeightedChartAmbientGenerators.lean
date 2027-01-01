import EPIPaperISexticOriginalCobleActualEiWeightedCompareAmbientGenerators

/-! Keep the same actual cofinal affine and its true closed E_i
residue map, but replace both generators by the literal restrictions
of prescribed genuine ambient generators. The regular pair is
preserved by the exact unit comparison; this is not a new chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.IdealSheafData
open EPI.ActualRegularPrincipalClosedAffine EPIPaperI.CobleWeightedActualCoefficientClasses
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i

def originalCobleActualEiWeightedChartWithAmbientGenerators
    (i : Fin 10) (r : C K v i) (U : (Y K v).affineOpens)
    (h : r.A.val ≤ U.val) (a b : Γ(Y K v,U.val))
    (ha : (J K v).ideal U = Ideal.span {a})
    (hb : (V K v).ideal U = Ideal.span {b}) : C K v i := by
  let f := (Y K v).presheaf.map (homOfLE h).op
  let a' := f a
  let b' := f b
  have hU : (J K v).ideal r.A = Ideal.span (Set.singleton a') :=
    ((J K v).map_ideal h).symm.trans ((congrArg (Ideal.map f.hom) ha).trans
      ((Ideal.map_span f.hom _).trans (congrArg Ideal.span Set.image_singleton)))
  have hV : (V K v).ideal r.A = Ideal.span (Set.singleton b') :=
    ((V K v).map_ideal h).symm.trans ((congrArg (Ideal.map f.hom) hb).trans
      ((Ideal.map_span f.hom _).trans (congrArg Ideal.span Set.image_singleton)))
  have hVeq : Ideal.span (Set.singleton b') = Ideal.span (Set.singleton r.oldEquation) :=
    hV.symm.trans r.old_ideal
  have hUeq : Ideal.span (Set.singleton a') = Ideal.span (Set.singleton r.radius) :=
    hU.symm.trans r.radius_ideal
  have hReg : IsRegular b' := by
    obtain ⟨α,γ,hα,hγ⟩ := original_coble_actual_Ei_weighted_generators_compare_ambient K v i r U h a b ha hb
    change b' = (↑γ : Γ(Y K v,r.A.val))*r.oldEquation at hγ
    rw [hγ]
    exact γ.isRegular.mul r.old_regular
  have hR : IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.singleton b')) a') := by
    obtain ⟨α,γ,hα,hγ⟩ := original_coble_actual_Ei_weighted_generators_compare_ambient K v i r U h a b ha hb
    change a' = (↑α : Γ(Y K v,r.A.val))*r.radius at hα
    rw [hVeq,hα,map_mul]
    exact ((α.isUnit.map (Ideal.Quotient.mk (Ideal.span (Set.singleton r.oldEquation)))).isRegular.left).mul
      r.radius_mod_old_regular
  have hp : pairIdeal a' b' = pairIdeal r.radius r.oldEquation := congrArg₂ (· ⊔ ·) hUeq hVeq
  let e := (Ideal.quotEquivOfEq hp).trans r.residue
  refine ⟨r.A,a',b',hU,hV,hReg,hR,e,?_⟩
  intro z
  exact (congrArg r.residue (Ideal.quotEquivOfEq_mk hp z)).trans (r.residue_on_coeff z)

theorem original_coble_actual_Ei_weighted_chart_with_ambient_generators_readback
    (i : Fin 10) (r : C K v i) (U : (Y K v).affineOpens)
    (h : r.A.val ≤ U.val) (a b : Γ(Y K v,U.val))
    (ha : (J K v).ideal U = Ideal.span {a})
    (hb : (V K v).ideal U = Ideal.span {b}) :
    let c := originalCobleActualEiWeightedChartWithAmbientGenerators K v i r U h a b ha hb
    c.A = r.A ∧
      HEq c.radius ((Y K v).presheaf.map (homOfLE h).op a) ∧
      HEq c.oldEquation ((Y K v).presheaf.map (homOfLE h).op b) :=
  ⟨rfl,HEq.rfl,HEq.rfl⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
