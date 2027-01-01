import BiranIINativeOriginalClosedCurveFieldDegree
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-! Original II Prop2.1 actual generic degree readback along the
literal native generic-stalk fibre comparison. The chosen finite
extension fraction field E is identified canonically with the
function-field stalk at the extension DVR. The actual ambient
comparison q and exact same ideal equality I.comap q.hom=J are
supplied unchanged by the actual integral trait curve closure.
Degrees of EVERY actual Pic class agree over these native fields.
No reselected curve and no missing field equivalence assumed. -/
namespace BiranII.NativeOriginalTraitGenericStalkDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_trait_generic_stalk_degree
    (D E : Type u) [CommRing D] [IsDomain D] [Field E]
    [Algebra D E] [IsFractionRing D E]
    {X Y : Scheme.{u}} (pD : X ⟶ Spec (CommRingCat.of D)) [IsProper pD]
    (pE : Y ⟶ Spec (CommRingCat.of E))
    (q : Y ≅ pullback pD ((Spec (CommRingCat.of D)).fromSpecStalk
      (genericPoint (Spec (CommRingCat.of D)))))
    (J : Y.IdealSheafData)
    (I : (pullback pD ((Spec (CommRingCat.of D)).fromSpecStalk
      (genericPoint (Spec (CommRingCat.of D))))).IdealSheafData)
    (hI : I.comap q.hom = J)
    (hp : q.hom ≫ pullback.snd pD ((Spec (CommRingCat.of D)).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of D)))) =
      pE ≫ (specFractionRingIsoFunctionField D E).hom) :
    let S := Spec (CommRingCat.of D)
    let τ := S.fromSpecStalk (genericPoint S)
    let X_η := pullback pD τ
    let pη := pullback.snd pD τ
    letI : J.subscheme.Over (Spec (CommRingCat.of E)) := ⟨J.subschemeι ≫ pE⟩
    letI : I.subscheme.Over (Spec S.functionField) := ⟨I.subschemeι ≫ pη⟩
    ∀ A : LineBundleClass X_η,
      intersectionNumber E (J.subschemeι ≫ q.hom) A =
        intersectionNumber S.functionField I.subschemeι A := by
  intro S τ X_η pη
  let F := S.functionField
  let _ : Field F := inferInstanceAs (Field S.functionField)
  let φ : F →+* E :=
    (IsLocalization.algEquiv (nonZeroDivisors D) S.functionField E).toRingEquiv.toRingHom
  let _ : Algebra F E := φ.toAlgebra
  let a := Spec.map (CommRingCat.ofHom (algebraMap F E))
  let e := specFractionRingIsoFunctionField D E
  have he : a = e.hom := rfl
  let _ : IsIso a := he.symm ▸ inferInstanceAs (IsIso e.hom)
  let _ : Y.Over (Spec (CommRingCat.of E)) := ⟨pE⟩
  let _ : X_η.Over (Spec S.functionField) := ⟨pη⟩
  let _ : IsProper pη := inferInstanceAs (IsProper (pullback.snd pD τ))
  let _ : IsProper (X_η ↘ Spec S.functionField) := inferInstanceAs (IsProper pη)
  have hp' : q.hom ≫ pη = pE ≫ a :=
    hp.trans (congrArg (fun z => pE ≫ z) he.symm)
  have H : IsPullback q.hom pE pη a := IsPullback.of_horiz_isIso ⟨hp'⟩
  exact BiranII.NativeOriginalClosedCurveFieldDegree.actual_native_original_closed_curve_field_degree
    F E pη pE q.hom H I J hI.symm

end
end BiranII.NativeOriginalTraitGenericStalkDegree
