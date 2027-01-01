import BiranIINativeOriginalTraitGenericStalkDegree
import BiranIINativeOriginalGenericClosureDegreeReadback

/-! Original II Prop2.1 direct generic degree conservation readback:
for the actual chosen finite extension E and actual native generic
stalk ideal I, the exact given J on Y is related by the very same
ambient iso q and same ideal identity from original trait closure.
Its degree on EVERY relative line equals the native generic-residue
degree of the exact schematic closure W=I.map j. No new curve or
missing residue degree identity; both exact native parents are used. -/
namespace BiranII.NativeOriginalTraitGenericClosureInputDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeOriginalFlatCurveDegree BiranII.NativeOriginalGenericClosureDegreeReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_trait_generic_closure_input_degree
    (D E : Type u) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field E] [Algebra D E] [IsFractionRing D E]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of D))]
    [IsProper (X ↘ Spec (CommRingCat.of D))]
    (pE : Y ⟶ Spec (CommRingCat.of E))
    (q : Y ≅ pullback (X ↘ Spec (CommRingCat.of D)) ((Spec (CommRingCat.of D)).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of D)))))
    (J : Y.IdealSheafData)
    (I : (pullback (X ↘ Spec (CommRingCat.of D)) ((Spec (CommRingCat.of D)).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of D))))).IdealSheafData)
    [IsIntegral I.subscheme] (hDim : topologicalKrullDim I.subscheme ≤ 1)
    (hI : I.comap q.hom = J)
    (hp : q.hom ≫ pullback.snd (X ↘ Spec (CommRingCat.of D))
        ((Spec (CommRingCat.of D)).fromSpecStalk (genericPoint (Spec (CommRingCat.of D)))) =
      pE ≫ (specFractionRingIsoFunctionField D E).hom) :
    let S := Spec (CommRingCat.of D)
    let r := X ↘ S
    let p : PrimeSpectrum D := genericPoint S
    let τ := S.fromSpecStalk p
    let j := pullback.fst r τ
    let W := I.map j
    letI : J.subscheme.Over (Spec (CommRingCat.of E)) := ⟨J.subschemeι ≫ pE⟩
    letI : W.subscheme.Over (Spec (CommRingCat.of D)) := ⟨W.subschemeι ≫ r⟩
    ∀ L : InvertibleSheaf X,
      intersectionNumber E (J.subschemeι ≫ q.hom ≫ j) (LineBundleClass.mk L) =
        originalFibreDegree ((InvertibleSheaf.pullback W.subschemeι).obj L) p := by
  intro S r p τ j W
  let F := S.functionField
  let _ : J.subscheme.Over (Spec (CommRingCat.of E)) := ⟨J.subschemeι ≫ pE⟩
  let _ : I.subscheme.Over (Spec S.functionField) := ⟨I.subschemeι ≫ pullback.snd r τ⟩
  let _ : W.subscheme.Over (Spec (CommRingCat.of D)) := ⟨W.subschemeι ≫ r⟩
  let _ : IsProper r := inferInstanceAs (IsProper (X ↘ Spec (CommRingCat.of D)))
  have hInput :=
    BiranII.NativeOriginalTraitGenericStalkDegree.actual_native_original_trait_generic_stalk_degree
      D E r pE q J I hI hp
  have hRes := actual_native_original_generic_closure_degree_readback (R := D) I hDim
  intro L
  let A := LineBundleClass.pullback j (LineBundleClass.mk L)
  calc
    _ = intersectionNumber E (J.subschemeι ≫ q.hom) A := by
      rw [intersectionNumber_def,intersectionNumber_def,show A =
        LineBundleClass.pullback j (LineBundleClass.mk L) from rfl,
        LineBundleClass.pullback_comp,Category.assoc]
    _ = intersectionNumber F I.subschemeι A := hInput A
    _ = ((InvertibleSheaf.pullback (I.subschemeι ≫ j)).obj L).eulerDegree F := by
      rw [intersectionNumber_def,show A = LineBundleClass.pullback j
        (LineBundleClass.mk L) from rfl,LineBundleClass.pullback_comp,
        LineBundleClass.pullback_mk,LineBundleClass.eulerDegree_mk]
    _ = _ := hRes L

end
end BiranII.NativeOriginalTraitGenericClosureInputDegree
