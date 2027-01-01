import AuditBiranIINativeOrderedParameterEtaleLiteral
import BiranIINativeOrderedJointAxisPolynomial
import BiranIINativeOrderedAffineParameterOpen
import BiranIINativeIndependentChartGenericPoint
import EPINativeOrderedCountableConfiguration

/-! Independent actual coordinate values on the full finite ordered roster imply genericity of
that very ordered configuration point. The joint étale map is the actual finite product of the
chosen individual étale chart maps, with literal native parameter point and polynomial generator
readback. Apply the locally quasi-finite generic-point theorem to the actual chart. -/
namespace BiranII.NativeOrderedJointCoordinateGenericPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeFiniteOrderedParameterRing BiranII.NativeFiniteOrderedParameterGeometry
open BiranII.NativeOrderedJointAxisPolynomial BiranII.NativeOrderedAffineParameterOpen
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedParameterEtale.Literal
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ordered_independent_joint_coordinate_generic_point
    (k F : Type u) [Field k] [Field F] [Algebra k F]
    {Y : Scheme.{u}} (π : Y ⟶ Spec (.of k)) [GeometricallyIntegral π] [LocallyOfFiniteType π]
    (n : ℕ) (A : Fin n → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (c : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hEta : ∀ i, Etale (Spec.map (CommRingCat.ofHom (c i).toRingHom)))
    (Q : ∀ i, A i →ₐ[k] F)
    (hAI : AlgebraicIndependent k (fun a : OrderedJointAxis.{u} n =>
      Q a.1.down (c a.1.down (MvPolynomial.X a.2)))) :
    ∃ q : Spec (.of F) ⟶ orderedPower π n,
      q ≫ orderedGround π n = Spec.map (CommRingCat.ofHom (algebraMap k F)) ∧
      (∀ i, q ≫ orderedProjection π n i = Spec.map (CommRingCat.ofHom (Q i).toRingHom) ≫ v i) ∧
      q (genericPoint (Spec (.of F))) = (by
        let _ : IsIntegral (orderedPower π n) :=
          EPI.NativeOrderedCountableConfiguration.actual_orderedPower_integral k π n
        exact genericPoint (orderedPower π n)) := by
  classical
  let B := orderedAxisPolynomialFamily k n
  let D := orderedParameterPoint B (fun i => (orderedParameterInclusion A i).comp (c i))
  let e := nativeOrderedJointAxisEquiv k n
  let J := D.comp e.symm.toAlgHom
  let j : orderedParameterScheme A ⟶ Spec (.of (MvPolynomial (OrderedJointAxis.{u} n) k)) :=
    Spec.map (CommRingCat.ofHom J.toRingHom)
  have hD : Etale (Spec.map (CommRingCat.ofHom D.toRingHom)) :=
    (literal_actual_native_ordered_parameter_alg_map_etale A B c hEta).1
  let ξ := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  have hξ : ξ.inv = Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) := rfl
  let _ : IsIso (Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom)) := by
    rw [← hξ]; infer_instance
  have hj : j = Spec.map (CommRingCat.ofHom D.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) := by
    change Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom ≫
      CommRingCat.ofHom D.toRingHom) = _
    exact Spec.map_comp _ _
  let hMult : MorphismProperty.IsMultiplicative (@Etale : MorphismProperty Scheme.{u}) :=
    inferInstance
  let _ : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    hMult.toIsStableUnderComposition
  let _ : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    hMult.toContainsIdentities
  let hRH : HasRingHomProperty (@Etale : MorphismProperty Scheme.{u}) (@RingHom.Etale) :=
    inferInstance
  let _ : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) := by
    rw [hRH.eq_affineLocally']
    exact affineLocally_respectsIso (@RingHom.Etale) RingHom.Etale.respectsIso
  have hIsoEta : Etale (Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom)) :=
    MorphismProperty.of_isIso (@Etale : MorphismProperty Scheme.{u}) _
  let _ : Etale j := by
    rw [hj]
    exact MorphismProperty.comp_mem (@Etale : MorphismProperty Scheme.{u}) _ _ hD hIsoEta
  let _ : LocallyQuasiFinite j := inferInstance
  let P := orderedParameterPoint A Q
  let m : Spec (.of F) ⟶ orderedParameterScheme A := Spec.map (CommRingCat.ofHom P.toRingHom)
  let vals (a : OrderedJointAxis.{u} n) := Q a.1.down (c a.1.down (MvPolynomial.X a.2))
  have hEval : P.comp J = MvPolynomial.aeval vals := by
    apply MvPolynomial.algHom_ext
    rintro ⟨⟨i⟩,r⟩
    change P (D (e.symm (MvPolynomial.X (⟨i⟩,r)))) =
      (MvPolynomial.aeval vals) (MvPolynomial.X (⟨i⟩,r))
    rw [actual_native_ordered_joint_axis_equiv_symm_X,MvPolynomial.aeval_X]
    change orderedParameterPoint A Q (orderedParameterPoint B
      (fun i => (orderedParameterInclusion A i).comp (c i))
      (orderedParameterInclusion B i (MvPolynomial.X r))) = vals (⟨i⟩,r)
    rw [orderedParameterPoint_inclusion]
    change orderedParameterPoint A Q (orderedParameterInclusion A i (c i (MvPolynomial.X r))) =
      Q i (c i (MvPolynomial.X r))
    exact orderedParameterPoint_inclusion A Q i _
  have hRing : CommRingCat.ofHom J.toRingHom ≫ CommRingCat.ofHom P.toRingHom =
      CommRingCat.ofHom (MvPolynomial.aeval vals).toRingHom :=
    CommRingCat.hom_ext (congrArg (fun f : MvPolynomial (OrderedJointAxis.{u} n) k →ₐ[k] F => f.toRingHom) hEval)
  have hQ : m ≫ j = Spec.map (CommRingCat.ofHom (MvPolynomial.aeval vals).toRingHom) :=
    (Spec.map_comp _ _).symm.trans (congrArg (fun z => Spec.map z) hRing)
  obtain ⟨eV,hVG,hVP⟩ := actual_ordered_affine_parameter_open_iso π A v hv
  let z : orderedParameterScheme A ⟶ orderedPower π n :=
    eV.hom ≫ (orderedChartOpen π A v).ι
  let _ : IsOpenImmersion z := inferInstance
  let _ : IsIntegral (orderedPower π n) :=
    EPI.NativeOrderedCountableConfiguration.actual_orderedPower_integral k π n
  let _ : Nonempty (orderedParameterScheme A) := ⟨m (genericPoint (Spec (.of F)))⟩
  let _ : IsIntegral (orderedParameterScheme A) := isIntegral_of_isOpenImmersion z
  let _ : IsAffine (orderedParameterScheme A) := inferInstanceAs (IsAffine (Spec (.of (orderedParameterRing A))))
  have hGen : (m ≫ z) (genericPoint (Spec (.of F))) = genericPoint (orderedPower π n) :=
    BiranII.NativeIndependentChartGenericPoint.actual_native_independent_open_chart_generic_point
      j m vals hAI hQ z
  have hMG : m ≫ orderedParameterGround A = Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
    have h :
        CommRingCat.ofHom (algebraMap k (orderedParameterRing A)) ≫ CommRingCat.ofHom P.toRingHom =
          CommRingCat.ofHom (algebraMap k F) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact P.commutes x
    exact (Spec.map_comp _ _).symm.trans (congrArg (fun r => Spec.map r) h)
  have hMP (i : Fin n) : m ≫ orderedParameterProjection A i =
      Spec.map (CommRingCat.ofHom (Q i).toRingHom) := by
    have h : CommRingCat.ofHom (orderedParameterInclusion A i).toRingHom ≫
        CommRingCat.ofHom P.toRingHom = CommRingCat.ofHom (Q i).toRingHom := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact orderedParameterPoint_inclusion A Q i x
    exact (Spec.map_comp _ _).symm.trans (congrArg (fun r => Spec.map r) h)
  refine ⟨m ≫ z,?_,?_,hGen⟩
  · calc
      _ = m ≫ orderedParameterGround A := by rw [Category.assoc]; exact congrArg (fun r => m ≫ r) hVG
      _ = _ := hMG
  · intro i
    calc
      _ = m ≫ (orderedParameterProjection A i ≫ v i) := by
        rw [Category.assoc]; exact congrArg (fun r => m ≫ r) (hVP i)
      _ = _ := by rw [← Category.assoc,hMP i]

end
end BiranII.NativeOrderedJointCoordinateGenericPoint
