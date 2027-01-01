import BiranIINativeOriginalTraitGenericCurve
import BiranIINativeOriginalClosureEffectiveCycle

/-! Original II Prop2.1 actual finite-extension trait closure:
the same descended native integral curve on (X_F)_E is transported
to the literal generic stalk of the actual base-changed X_D and
then closed schematically. Its closure is integral proper flat
surjective, its generic ideal is the exact given ideal, and one
effective central one-cycle gives conservation of every actual
line degree. This does not assert original VG or test the original
component nef hypotheses yet. -/
namespace BiranII.NativeOriginalTraitIntegralCurveClosure
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData TauCeti TauCeti.AlgebraicGeometry
open BiranII.NativeOriginalGenericCurveClosure BiranII.NativeOriginalFlatCurveDegree
open BiranII.NativeCentralCycleComponentRoster BiranII.NativeCentralCycleEffectiveDegree
open BiranII.NativeOriginalClosureEffectiveCycle
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_trait_integral_curve_closure
    (R F D E : Type u) [CommRing R] [Field F] [Algebra R F]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Field E] [Algebra F E] [Algebra D E] [IsFractionRing D E]
    (b : R →+* D)
    (hComp : (algebraMap D E).comp b = (algebraMap F E).comp (algebraMap R F))
    {X : Scheme.{u}} (r : X ⟶ Spec (CommRingCat.of R)) [IsProper r]
    (J : (pullback (pullback.snd r
      (Spec.map (CommRingCat.ofHom (algebraMap R F))))
        (Spec.map (CommRingCat.ofHom (algebraMap F E)))).IdealSheafData)
    [IsIntegral J.subscheme] (hDim : topologicalKrullDim J.subscheme ≤ 1)
    (p q : PrimeSpectrum D) (hpq : p ≤ q) :
    let aF := Spec.map (CommRingCat.ofHom (algebraMap R F))
    let aFE := Spec.map (CommRingCat.ofHom (algebraMap F E))
    let aD := Spec.map (CommRingCat.ofHom b)
    let _X_F := pullback r aF
    let X_D := pullback r aD
    let X_E := pullback (pullback.snd r aF) aFE
    let τD := (Spec (CommRingCat.of D)).fromSpecStalk
      (genericPoint (Spec (CommRingCat.of D)))
    let e := specFractionRingIsoFunctionField D E
    let pD := pullback.snd r aD
    let X_η := pullback pD τD
    ∃ (q₀ : X_E ≅ X_η) (I : X_η.IdealSheafData) (v : J.subscheme ≅ I.subscheme),
      I.comap q₀.hom = J ∧
      q₀.hom ≫ pullback.fst pD τD ≫ pullback.fst r aD =
        pullback.fst (pullback.snd r aF) aFE ≫ pullback.fst r aF ∧
      q₀.hom ≫ pullback.snd pD τD = pullback.snd (pullback.snd r aF) aFE ≫ e.hom ∧
      v.hom ≫ I.subschemeι = J.subschemeι ≫ q₀.hom ∧
      IsIntegral I.subscheme ∧ topologicalKrullDim I.subscheme = topologicalKrullDim J.subscheme ∧
      let j := pullback.fst pD τD
      let W := I.map j
      let g := W.subschemeι ≫ pD
      letI : W.subscheme.Over (Spec (CommRingCat.of D)) := ⟨g⟩
      IsIntegral W.subscheme ∧ Flat g ∧ IsProper g ∧ Function.Surjective g ∧ W.comap j = I ∧
      let a := Spec.map (CommRingCat.ofHom (algebraMap D q.asIdeal.ResidueField))
      let C := pullback g a
      let jC := pullback.fst g a
      letI : C.Over (Spec (CommRingCat.of q.asIdeal.ResidueField)) := ⟨pullback.snd g a⟩
      ∃ ds : List (irreducibleComponents C × ℕ),
        (∀ d ∈ ds, topologicalKrullDim (originalReducedComponentIdeal C d.1).subscheme = 1 ∧
          0 < d.2) ∧
        ∀ L : InvertibleSheaf X_D,
          originalFibreDegree ((InvertibleSheaf.pullback W.subschemeι).obj L) p =
            (ds.map (fun d => (d.2 : ℤ) * centralReducedComponentDegree q.asIdeal.ResidueField
              ((InvertibleSheaf.pullback jC).obj ((InvertibleSheaf.pullback W.subschemeι).obj L))
              d.1)).sum := by
  intro aF aFE aD _X_F X_D X_E τD e pD X_η
  obtain ⟨q₀,I,v,hId,hX,hp,hv,hInt,hDimI⟩ :=
    BiranII.NativeOriginalTraitGenericCurve.actual_native_original_trait_generic_curve
      R F D E b hComp r J
  let _ : IsIntegral I.subscheme := hInt
  let _ : X_D.Over (Spec (CommRingCat.of D)) := ⟨pD⟩
  let _ : IsProper pD := inferInstanceAs (IsProper (pullback.snd r aD))
  let _ : IsProper (X_D ↘ Spec (CommRingCat.of D)) := inferInstanceAs (IsProper pD)
  let S := Spec (CommRingCat.of D)
  let _ : IsIntegral S := inferInstanceAs (IsIntegral (Spec (CommRingCat.of D)))
  let _ : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of D)))
  let _ : IsNormalScheme S := inferInstanceAs (IsNormalScheme (Spec (CommRingCat.of D)))
  have hSdim : topologicalKrullDim S ≤ 1 := by
    change topologicalKrullDim (Spec (CommRingCat.of D)) ≤ 1
    rw [topologicalKrullDim_Spec,IsDiscreteValuationRing.ringKrullDim_eq_one]
  let _ : ∀ x : CodimensionOnePoint S, IsDiscreteValuationRing (S.presheaf.stalk (x : S)) :=
    fun x => IsNormalScheme.isDiscreteValuationRing_stalk (x : S) x.property
  have hVal (s : S) : ValuationRing (S.presheaf.stalk s) :=
    TauCeti.AlgebraicGeometry.Scheme.valuationRing_stalk_of_topologicalKrullDim_le_one hSdim s
  obtain ⟨hW,hFlat,hProper,hSurj,hComap,_,_⟩ :=
    actual_native_original_generic_integral_closure hVal pD I
  obtain ⟨ds,hds,hDegree⟩ :=
    @actual_native_original_closure_effective_cycle D inferInstance inferInstance inferInstance
      X_D inferInstance inferInstance I hInt (hDimI.trans_le hDim) p q hpq
  exact ⟨q₀,I,v,hId,hX,hp,hv,hInt,hDimI,hW,hFlat,hProper,hSurj,hComap,ds,hds,hDegree⟩

end
end BiranII.NativeOriginalTraitIntegralCurveClosure
