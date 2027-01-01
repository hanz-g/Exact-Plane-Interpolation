import BiranIINativeOriginalTraitCentralFibreComparison
import BiranIINativeOriginalCentralComponentDegreeReadback
import BiranIINativeCentralCycleEffectiveDegree
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! Original II Prop2.1 actual central contribution. The same finite
DVR extension gives the actual old central fibre isomorphism; the
schematic closure W has a native closed central fibre C₀ in this
central surface. Each actual reduced irreducible component d of C₀
factors through every original component containing its generic
image. All degrees of the SAME relative line L on the original total
space are exactly the old marked component intersections, preserving
the actual field and both projections. Effective multiplicities may
then be supplied by the existing actual central cycle theorem.
No VG or nef conclusion is assumed. -/
namespace BiranII.NativeOriginalTraitCentralCurveContribution
open IsLocalRing AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeCentralCycleComponentRoster BiranII.NativeCentralCycleEffectiveDegree
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_original_trait_central_curve_contribution
    (R C : Type u) [CommRing R] [IsLocalRing R] [IsAlgClosed (ResidueField R)]
    [CommRing C] [Algebra R C] [Module.Finite R C]
    (Q : Ideal C) [Q.IsMaximal]
    (hb : IsLocalHom ((algebraMap C (Localization.AtPrime Q)).comp (algebraMap R C)))
    {X : Scheme.{u}} (r : X ⟶ Spec (CommRingCat.of R)) [IsProper r]
    (W : (pullback r (Spec.map (CommRingCat.ofHom
      ((algebraMap C (Localization.AtPrime Q)).comp (algebraMap R C))))).IdealSheafData)
    {ι : Type w} [Finite ι]
    (I : ι → (pullback r
      (Spec.map (CommRingCat.ofHom (algebraMap R (maximalIdeal R).ResidueField)))).IdealSheafData)
    (hUnion : (⨅ i, I i) = ⊥) :
    let D := Localization.AtPrime Q
    let b := (algebraMap C D).comp (algebraMap R C)
    let kR := (maximalIdeal R).ResidueField
    let kD := (maximalIdeal D).ResidueField
    let aR := Spec.map (CommRingCat.ofHom (algebraMap R kR))
    let aD := Spec.map (CommRingCat.ofHom (algebraMap D kD))
    let t := Spec.map (CommRingCat.ofHom b)
    let _X_D := pullback r t
    let jD := pullback.fst r t
    let pD := pullback.snd r t
    let X₀ := pullback r aR
    let X_D₀ := pullback pD aD
    let C₀ := pullback (W.subschemeι ≫ pD) aD
    let jC := pullback.fst (W.subschemeι ≫ pD) aD
    let pC := pullback.snd (W.subschemeι ≫ pD) aD
    letI : C₀.Over (Spec (CommRingCat.of kD)) := ⟨pC⟩
    ∃ (e : kR ≃+* kD) (w : X_D₀ ≅ X₀) (m : C₀ ⟶ X_D₀),
      IsClosedImmersion m ∧
      e.toRingHom.comp (algebraMap R kR) = (algebraMap D kD).comp b ∧
      w.hom ≫ pullback.fst r aR = pullback.fst pD aD ≫ jD ∧
      w.hom ≫ pullback.snd r aR = pullback.snd pD aD ≫ Spec.map (CommRingCat.ofHom e.toRingHom) ∧
      m ≫ pullback.fst pD aD = jC ≫ W.subschemeι ∧
      m ≫ pullback.snd pD aD = pC ∧
      ∀ d : irreducibleComponents C₀,
        let V := (originalReducedComponentIdeal C₀ d).subscheme
        letI : IsIntegral V := isIntegral_subscheme_vanishingIdeal d.property.1
        let v := (originalReducedComponentIdeal C₀ d).subschemeι
        let pV := v ≫ pC
        let f := v ≫ m ≫ w.hom
        letI : V.Over (Spec (CommRingCat.of kR)) :=
          ⟨pV ≫ Spec.map (CommRingCat.ofHom e.toRingHom)⟩
        (∃ i, f (genericPoint V) ∈ (I i).support) ∧
          ∀ i, f (genericPoint V) ∈ (I i).support →
            ∃ j : V ⟶ (I i).subscheme,
              IsClosedImmersion j ∧ j ≫ (I i).subschemeι = f ∧
              ∀ L : InvertibleSheaf X,
                centralReducedComponentDegree kD
                  ((InvertibleSheaf.pullback jC).obj
                    ((InvertibleSheaf.pullback W.subschemeι).obj ((InvertibleSheaf.pullback jD).obj L))) d =
                  intersectionNumber kR j (LineBundleClass.pullback (I i).subschemeι
                    (LineBundleClass.pullback (pullback.fst r aR) (LineBundleClass.mk L))) := by
  intro D b kR kD aR aD t X_D jD pD X₀ X_D₀ C₀ jC pC
  let _ : C₀.Over (Spec (CommRingCat.of kD)) := ⟨pC⟩
  obtain ⟨e,w,he,hwX,hwP⟩ :=
    BiranII.NativeOriginalTraitCentralFibreComparison.actual_native_original_trait_central_fibre_comparison
      R C Q hb r
  let p₀ := pullback.snd pD aD
  let j₀ := pullback.fst pD aD
  have hCond : (jC ≫ W.subschemeι) ≫ pD = pC ≫ aD :=
    (Category.assoc _ _ _).trans pullback.condition
  let m : C₀ ⟶ X_D₀ := pullback.lift (jC ≫ W.subschemeι) pC hCond
  have hmX : m ≫ j₀ = jC ≫ W.subschemeι := pullback.lift_fst _ _ _
  have hmP : m ≫ p₀ = pC := pullback.lift_snd _ _ _
  have hOuter : IsPullback jC (m ≫ p₀) (W.subschemeι ≫ pD) aD := by
    rw [hmP]
    exact IsPullback.of_hasPullback (W.subschemeι ≫ pD) aD
  have H : IsPullback jC m W.subschemeι j₀ :=
    hOuter.of_bot hmX.symm (IsPullback.of_hasPullback pD aD)
  let hClosed : IsClosedImmersion m :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) H
      (inferInstanceAs (IsClosedImmersion W.subschemeι))
  let _ : IsClosedImmersion m := hClosed
  let _ : IsProper pD := inferInstanceAs (IsProper (pullback.snd r t))
  let _ : IsProper pC := inferInstanceAs (IsProper (pullback.snd (W.subschemeι ≫ pD) aD))
  refine ⟨e,w,m,hClosed,he,hwX,hwP,hmX,hmP,fun d => ?_⟩
  let P := originalReducedComponentIdeal C₀ d
  let V := P.subscheme
  let v := P.subschemeι
  let pV := v ≫ pC
  let f : V ⟶ X₀ := v ≫ m ≫ w.hom
  let _ : IsIntegral V := isIntegral_subscheme_vanishingIdeal d.property.1
  let _ : IsProper pV := inferInstanceAs (IsProper (P.subschemeι ≫ pC))
  let _ : IsClosedImmersion f := inferInstanceAs (IsClosedImmersion (P.subschemeι ≫ m ≫ w.hom))
  let _ : V.Over (Spec (CommRingCat.of kR)) :=
    ⟨pV ≫ Spec.map (CommRingCat.ofHom e.toRingHom)⟩
  let _ : V.Over (Spec (CommRingCat.of kD)) := ⟨pV⟩
  obtain ⟨hFound,hFactor⟩ :=
    BiranII.NativeOriginalCentralComponentDegreeReadback.actual_native_original_central_component_degree_readback
      kR kD e pV f I hUnion
  have hOrig : f ≫ pullback.fst r aR = v ≫ jC ≫ W.subschemeι ≫ jD := by
    calc
      _ = v ≫ m ≫ w.hom ≫ pullback.fst r aR := by
        dsimp only [f]
        simp only [Category.assoc]
      _ = v ≫ m ≫ j₀ ≫ jD := congrArg (fun z => v ≫ m ≫ z) hwX
      _ = v ≫ (m ≫ j₀) ≫ jD := congrArg (fun z => v ≫ z) (Category.assoc _ _ _).symm
      _ = v ≫ (jC ≫ W.subschemeι) ≫ jD := congrArg (fun z => v ≫ z ≫ jD) hmX
      _ = _ := congrArg (fun z => v ≫ z) (Category.assoc _ _ _)
  refine ⟨hFound,fun i hi => ?_⟩
  obtain ⟨j,hj,hjf,hDegree⟩ := hFactor i hi
  refine ⟨j,hj,hjf,fun L => ?_⟩
  let A := LineBundleClass.pullback (pullback.fst r aR) (LineBundleClass.mk L)
  have hRead : centralReducedComponentDegree kD
      ((InvertibleSheaf.pullback jC).obj
        ((InvertibleSheaf.pullback W.subschemeι).obj ((InvertibleSheaf.pullback jD).obj L))) d =
      intersectionNumber kD f A := by
    change ((InvertibleSheaf.pullback v).obj
      ((InvertibleSheaf.pullback jC).obj
        ((InvertibleSheaf.pullback W.subschemeι).obj ((InvertibleSheaf.pullback jD).obj L)))).eulerDegree kD = _
    calc
      _ = eulerDegree kD (LineBundleClass.pullback (v ≫ jC ≫ W.subschemeι ≫ jD) (LineBundleClass.mk L)) := by
        rw [← LineBundleClass.eulerDegree_mk]
        simp only [← LineBundleClass.pullback_mk,LineBundleClass.pullback_comp]
      _ = eulerDegree kD (LineBundleClass.pullback (f ≫ pullback.fst r aR) (LineBundleClass.mk L)) :=
        congrArg (fun z : V ⟶ X => eulerDegree kD (LineBundleClass.pullback z (LineBundleClass.mk L))) hOrig.symm
      _ = _ := by rw [intersectionNumber_def,show A = LineBundleClass.pullback
        (pullback.fst r aR) (LineBundleClass.mk L) from rfl,LineBundleClass.pullback_comp]
  exact hRead.trans (hDegree A)

end
end BiranII.NativeOriginalTraitCentralCurveContribution
