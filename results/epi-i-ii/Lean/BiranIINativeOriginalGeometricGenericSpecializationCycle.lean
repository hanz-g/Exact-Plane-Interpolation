import BiranIINativeOriginalTraitFiniteSpecializationCycle
import BiranIINativeOriginalGeometricCurveFiniteDescent
import BiranIINativeOriginalFiniteDvrExtension
import BiranIINativeOriginalClosedCurveFieldDegree

/-! Original II Prop2.1 first paragraph: a given geometric generic
actual integral curve, not a reselected finite-field curve. The exact
native finite descent retains its ideal, then the actual integral
closure local DVR and effective finite central cycle on the original
central fibre preserve every original relative line degree. The
positive finite roster is chosen before all line bundles. This is
not the separate relative-Hilbert very-general transfer. -/
namespace BiranII.NativeOriginalGeometricGenericSpecializationCycle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_original_geometric_generic_specialization_cycle
    (R F K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAlgClosed (ResidueField R)]
    [Field F] [Algebra R F] [IsFractionRing R F] [CharZero F]
    [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    {X : Scheme.{u}} (r : X ⟶ Spec (CommRingCat.of R)) [IsProper r]
    (hProj : let aF := Spec.map (CommRingCat.ofHom (algebraMap R F))
      let _ : (pullback r aF).Over (Spec (CommRingCat.of F)) := ⟨pullback.snd r aF⟩
      (pullback r aF).IsProjectiveOver F)
    (J : (pullback (pullback.snd r (Spec.map (CommRingCat.ofHom (algebraMap R F))))
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))).IdealSheafData)
    [hIntJ : IsIntegral J.subscheme] (hDim : topologicalKrullDim J.subscheme ≤ 1)
    {ι : Type w} [Finite ι]
    (I : ι → (pullback r
      (Spec.map (CommRingCat.ofHom (algebraMap R (maximalIdeal R).ResidueField)))).IdealSheafData)
    (hUnion : (⨅ i, I i) = ⊥) :
    let k := (maximalIdeal R).ResidueField
    let aR := Spec.map (CommRingCat.ofHom (algebraMap R k))
    let aF := Spec.map (CommRingCat.ofHom (algebraMap R F))
    let aFK := Spec.map (CommRingCat.ofHom (algebraMap F K))
    let jK := pullback.fst (pullback.snd r aF) aFK ≫ pullback.fst r aF
    let pK := pullback.snd (pullback.snd r aF) aFK
    let X₀ := pullback r aR
    let jR₀ := pullback.fst r aR
    let pR₀ := pullback.snd r aR
    letI : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨J.subschemeι ≫ pK⟩
    ∃ (s : ℕ) (V : Fin s → Scheme.{u})
      (pV : ∀ a, V a ⟶ Spec (CommRingCat.of k))
      (fV : ∀ a, V a ⟶ X₀) (n : Fin s → ℕ),
      (∀ a, IsIntegral (V a) ∧ IsProper (pV a) ∧ topologicalKrullDim (V a) = 1 ∧
        IsClosedImmersion (fV a) ∧ fV a ≫ pR₀ = pV a ∧ 0 < n a ∧
        (∃ i, ∃ j : V a ⟶ (I i).subscheme, IsClosedImmersion j ∧ j ≫ (I i).subschemeι = fV a) ∧
        (∀ i, Set.range (fV a) ⊆ ((I i).support : Set X₀) →
          ∃ j : V a ⟶ (I i).subscheme, IsClosedImmersion j ∧ j ≫ (I i).subschemeι = fV a)) ∧
      ∀ L : InvertibleSheaf X,
        intersectionNumber K (J.subschemeι ≫ jK) (LineBundleClass.mk L) =
          ∑ a : Fin s, (n a : ℤ) *
            (letI : (V a).Over (Spec (CommRingCat.of k)) := ⟨pV a⟩
             intersectionNumber k (fV a)
               (LineBundleClass.pullback jR₀ (LineBundleClass.mk L))) := by
  intro k aR aF aFK jK pK X₀ jR₀ pR₀
  let _ : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨J.subschemeι ≫ pK⟩
  let XF := pullback r aF
  let pF := pullback.snd r aF
  let _ : XF.Over (Spec (CommRingCat.of F)) := ⟨pF⟩
  let _ : XF.IsProjectiveOver F := hProj
  let _ : IsProper pF := inferInstanceAs (IsProper (pullback.snd r aF))
  obtain ⟨E,hFin,z,M,hz,hPB,hJ,hInt,hDimM,_hProperM⟩ :=
    @BiranII.NativeOriginalGeometricCurveFiniteDescent.actual_native_original_geometric_curve_finite_descent
      F K _ _ _ _ XF _ _ J hIntJ
  let _ : FiniteDimensional F E := hFin
  let _ : Algebra R K := ((algebraMap F K).comp (algebraMap R F)).toAlgebra
  let _ : IsScalarTower R F K := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra R E := inferInstanceAs (Algebra R E)
  let _ : IsScalarTower R F E := inferInstanceAs (IsScalarTower R F E)
  let C := integralClosure R E
  obtain ⟨hFinC,Q,hQ,_hLie,hDVR,hLocal,g,hFrac,hComp⟩ :=
    BiranII.NativeOriginalFiniteDvrExtension.actual_native_original_finite_dvr_extension R F E
  let _ : Module.Finite R C := hFinC
  let _ : Q.IsMaximal := hQ
  let _ : Q.IsPrime := hQ.isPrime
  let D := Localization.AtPrime Q
  let _ : IsDiscreteValuationRing D := hDVR
  let _ : Algebra D E := g.toAlgebra
  let _ : IsFractionRing D E := hFrac
  let _ : IsIntegral M.subscheme := hInt
  let aFE := Spec.map (CommRingCat.ofHom (algebraMap F E))
  let pE := pullback.snd (XF ↘ Spec (CommRingCat.of F)) aFE
  let jE := pullback.fst (XF ↘ Spec (CommRingCat.of F)) aFE ≫ pullback.fst r aF
  let _ : IsProper pE := inferInstanceAs (IsProper (pullback.snd pF aFE))
  let _ : M.subscheme.Over (Spec (CommRingCat.of E)) := ⟨M.subschemeι ≫ pE⟩
  obtain ⟨s,V,pV,fV,n,hFacts,hDeg⟩ :=
    @BiranII.NativeOriginalTraitFiniteSpecializationCycle.actual_native_original_trait_finite_specialization_cycle
      R C F E _ _ _ _ _ _ _ _ _ _ Q _ _ _ _ _ hLocal hComp X r _ M hInt
      (hDimM.trans_le hDim) ι _ I hUnion
  have hDegree :=
    BiranII.NativeOriginalClosedCurveFieldDegree.actual_native_original_closed_curve_field_degree
      E K pE pK z hPB M J hJ.symm
  have hRead : z ≫ jE = jK := by
    change z ≫ (pullback.fst (XF ↘ Spec (CommRingCat.of F)) aFE ≫ pullback.fst r aF) =
      pullback.fst (XF ↘ Spec (CommRingCat.of F)) aFK ≫ pullback.fst r aF
    calc
      _ = (z ≫ pullback.fst (XF ↘ Spec (CommRingCat.of F)) aFE) ≫ pullback.fst r aF :=
        (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun f : pullback (XF ↘ Spec (CommRingCat.of F)) aFK ⟶ XF =>
        f ≫ pullback.fst r aF) hz
  refine ⟨s,V,pV,fV,n,hFacts,fun L => ?_⟩
  let A := LineBundleClass.pullback jE (LineBundleClass.mk L)
  calc
    _ = intersectionNumber K (J.subschemeι ≫ z) A := by
      change eulerDegree K (LineBundleClass.pullback (J.subschemeι ≫ jK) (LineBundleClass.mk L)) =
        eulerDegree K (LineBundleClass.pullback (J.subschemeι ≫ z)
          (LineBundleClass.pullback jE (LineBundleClass.mk L)))
      have hComp : (J.subschemeι ≫ z) ≫ jE = J.subschemeι ≫ jK :=
        (Category.assoc _ _ _).trans (congrArg (fun f : pullback (XF ↘ Spec (CommRingCat.of F)) aFK ⟶ X =>
          J.subschemeι ≫ f) hRead)
      exact congrArg (eulerDegree K)
        ((LineBundleClass.pullback_comp (J.subschemeι ≫ z) jE (LineBundleClass.mk L)).trans
          (congrArg (fun f : J.subscheme ⟶ X => LineBundleClass.pullback f (LineBundleClass.mk L)) hComp)).symm
    _ = intersectionNumber E M.subschemeι A := hDegree A
    _ = intersectionNumber E (M.subschemeι ≫ jE) (LineBundleClass.mk L) := by
      change eulerDegree E (LineBundleClass.pullback M.subschemeι
        (LineBundleClass.pullback jE (LineBundleClass.mk L))) =
        eulerDegree E (LineBundleClass.pullback (M.subschemeι ≫ jE) (LineBundleClass.mk L))
      exact congrArg (eulerDegree E) (LineBundleClass.pullback_comp M.subschemeι jE (LineBundleClass.mk L))
    _ = _ := hDeg L

end
end BiranII.NativeOriginalGeometricGenericSpecializationCycle
