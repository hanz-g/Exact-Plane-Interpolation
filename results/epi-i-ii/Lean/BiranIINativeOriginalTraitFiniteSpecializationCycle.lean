import BiranIINativeOriginalTraitIntegralCurveClosure
import BiranIINativeOriginalTraitCentralCurveContribution
import BiranIINativeOriginalTraitGenericClosureInputDegree
import Mathlib.Data.List.OfFn

/-! Original Paper II Prop 2.1, effective central one-cycle of
the SAME chosen finite-field curve after actual native DVR extension.
Each component comes from the actual schematic closure's effective
cycle, mapped as an actual closed integral curve into the original
central fibre (over its actual original closed prime field).
The finite roster and positive multiplicities are independent of all
tested line bundles. Every original containing component gives an
actual closed factorization; all original line degrees are conserved.
This is the geometric specialization preceding the original Hilbert
very-general argument, which remains a separate required input. -/
namespace BiranII.NativeOriginalTraitFiniteSpecializationCycle
open IsLocalRing AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeOriginalFlatCurveDegree
open BiranII.NativeCentralCycleComponentRoster BiranII.NativeCentralCycleEffectiveDegree
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_original_trait_finite_specialization_cycle
    (R C F E : Type u) [CommRing R] [IsLocalRing R] [IsAlgClosed (ResidueField R)]
    [CommRing C] [Algebra R C] [Module.Finite R C]
    [Field F] [Algebra R F] [Field E] [Algebra F E]
    (Q : Ideal C) [Q.IsMaximal] [IsDomain (Localization.AtPrime Q)]
    [IsDiscreteValuationRing (Localization.AtPrime Q)]
    [Algebra (Localization.AtPrime Q) E] [IsFractionRing (Localization.AtPrime Q) E]
    (hb : IsLocalHom ((algebraMap C (Localization.AtPrime Q)).comp (algebraMap R C)))
    (hComp : (algebraMap (Localization.AtPrime Q) E).comp
        ((algebraMap C (Localization.AtPrime Q)).comp (algebraMap R C)) =
      (algebraMap F E).comp (algebraMap R F))
    {X : Scheme.{u}} (r : X ⟶ Spec (CommRingCat.of R)) [IsProper r]
    (J : (pullback (pullback.snd r (Spec.map (CommRingCat.ofHom (algebraMap R F))))
      (Spec.map (CommRingCat.ofHom (algebraMap F E)))).IdealSheafData)
    [IsIntegral J.subscheme] (hDim : topologicalKrullDim J.subscheme ≤ 1)
    {ι : Type w} [Finite ι]
    (I : ι → (pullback r
      (Spec.map (CommRingCat.ofHom (algebraMap R (maximalIdeal R).ResidueField)))).IdealSheafData)
    (hUnion : (⨅ i, I i) = ⊥) :
    let k := (maximalIdeal R).ResidueField
    let aR := Spec.map (CommRingCat.ofHom (algebraMap R k))
    let aF := Spec.map (CommRingCat.ofHom (algebraMap R F))
    let aFE := Spec.map (CommRingCat.ofHom (algebraMap F E))
    let jE := pullback.fst (pullback.snd r aF) aFE ≫ pullback.fst r aF
    let pE := pullback.snd (pullback.snd r aF) aFE
    let X₀ := pullback r aR
    let jR₀ := pullback.fst r aR
    let pR₀ := pullback.snd r aR
    letI : J.subscheme.Over (Spec (CommRingCat.of E)) := ⟨J.subschemeι ≫ pE⟩
    ∃ (s : ℕ) (V : Fin s → Scheme.{u})
      (pV : ∀ a, V a ⟶ Spec (CommRingCat.of k))
      (fV : ∀ a, V a ⟶ X₀) (n : Fin s → ℕ),
      (∀ a, IsIntegral (V a) ∧ IsProper (pV a) ∧ topologicalKrullDim (V a) = 1 ∧
        IsClosedImmersion (fV a) ∧ fV a ≫ pR₀ = pV a ∧ 0 < n a ∧
        (∃ i, ∃ j : V a ⟶ (I i).subscheme, IsClosedImmersion j ∧ j ≫ (I i).subschemeι = fV a) ∧
        (∀ i, Set.range (fV a) ⊆ ((I i).support : Set X₀) →
          ∃ j : V a ⟶ (I i).subscheme, IsClosedImmersion j ∧ j ≫ (I i).subschemeι = fV a)) ∧
      ∀ L : InvertibleSheaf X,
        intersectionNumber E (J.subschemeι ≫ jE) (LineBundleClass.mk L) =
          ∑ a : Fin s, (n a : ℤ) *
            (letI : (V a).Over (Spec (CommRingCat.of k)) := ⟨pV a⟩
             intersectionNumber k (fV a)
               (LineBundleClass.pullback jR₀ (LineBundleClass.mk L))) := by
  intro k aR aF aFE jE pE X₀ jR₀ pR₀
  let _ : J.subscheme.Over (Spec (CommRingCat.of E)) := ⟨J.subschemeι ≫ pE⟩
  let D := Localization.AtPrime Q
  let b : R →+* D := (algebraMap C D).comp (algebraMap R C)
  let kD := (maximalIdeal D).ResidueField
  let t := Spec.map (CommRingCat.ofHom b)
  let aD := Spec.map (CommRingCat.ofHom (algebraMap D kD))
  let X_D := pullback r t
  let jD := pullback.fst r t
  let pD := pullback.snd r t
  let S := Spec (CommRingCat.of D)
  let p : PrimeSpectrum D := genericPoint S
  let q : PrimeSpectrum D := ⟨maximalIdeal D,inferInstance⟩
  have hpq : p ≤ q := by
    have hp0 : p = (⊥ : PrimeSpectrum D) := genericPoint_eq_bot_of_affine (CommRingCat.of D)
    rw [hp0]
    exact bot_le
  let τ := S.fromSpecStalk p
  let jη := pullback.fst pD τ
  let _ : X_D.Over (Spec (CommRingCat.of D)) := ⟨pD⟩
  let _ : IsProper pD := inferInstanceAs (IsProper (pullback.snd r t))
  let _ : IsProper (X_D ↘ Spec (CommRingCat.of D)) := inferInstanceAs (IsProper pD)
  obtain ⟨q₀,Jη,vη,hId,hX,hp,hv,hInt,hDimI,hW,hFlat,hProper,hSurj,hComap,ds,hds,hDegree⟩ :=
    BiranII.NativeOriginalTraitIntegralCurveClosure.actual_native_original_trait_integral_curve_closure
      R F D E b hComp r J hDim p q hpq
  let _ : IsIntegral Jη.subscheme := hInt
  let W := Jη.map jη
  let g := W.subschemeι ≫ pD
  let _ : W.subscheme.Over (Spec (CommRingCat.of D)) := ⟨g⟩
  let _ : IsProper g := hProper
  let C₀ := pullback g aD
  let jC := pullback.fst g aD
  let pC := pullback.snd g aD
  let _ : C₀.Over (Spec (CommRingCat.of kD)) := ⟨pC⟩
  let _ : IsProper pC := inferInstanceAs (IsProper (pullback.snd g aD))
  obtain ⟨e,w,m,hClosed,he,hwX,hwP,hmX,hmP,hContrib⟩ :=
    BiranII.NativeOriginalTraitCentralCurveContribution.actual_native_original_trait_central_curve_contribution
      R C Q hb r W I hUnion
  let _ : IsClosedImmersion m := hClosed
  let s := Spec.map (CommRingCat.ofHom e.toRingHom)
  let _ : IsIso s := inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso e).hom))
  let P (a : Fin ds.length) := originalReducedComponentIdeal C₀ (ds.get a).1
  let V (a : Fin ds.length) := (P a).subscheme
  let v (a : Fin ds.length) := (P a).subschemeι
  let pV (a : Fin ds.length) : V a ⟶ Spec (CommRingCat.of k) := v a ≫ pC ≫ s
  let fV (a : Fin ds.length) : V a ⟶ X₀ := v a ≫ m ≫ w.hom
  let n (a : Fin ds.length) : ℕ := (ds.get a).2
  have hFacts (a : Fin ds.length) :
      IsIntegral (V a) ∧ IsProper (pV a) ∧ topologicalKrullDim (V a) = 1 ∧
      IsClosedImmersion (fV a) ∧ fV a ≫ pR₀ = pV a ∧ 0 < n a ∧
      (∃ i, ∃ j : V a ⟶ (I i).subscheme, IsClosedImmersion j ∧ j ≫ (I i).subschemeι = fV a) ∧
      (∀ i, Set.range (fV a) ⊆ ((I i).support : Set X₀) →
        ∃ j : V a ⟶ (I i).subscheme, IsClosedImmersion j ∧ j ≫ (I i).subschemeι = fV a) := by
    let _ : IsIntegral (V a) := isIntegral_subscheme_vanishingIdeal (ds.get a).1.property.1
    let _ : IsProper (pV a) := inferInstanceAs (IsProper ((P a).subschemeι ≫ pC ≫ s))
    let _ : IsClosedImmersion (fV a) := inferInstanceAs (IsClosedImmersion ((P a).subschemeι ≫ m ≫ w.hom))
    have hBase : fV a ≫ pR₀ = pV a := by
      calc
        _ = v a ≫ m ≫ (w.hom ≫ pR₀) := by
          dsimp only [fV]
          simp only [Category.assoc]
        _ = v a ≫ m ≫ (pullback.snd pD aD ≫ s) :=
          congrArg (fun z => v a ≫ m ≫ z) hwP
        _ = v a ≫ (m ≫ pullback.snd pD aD) ≫ s :=
          congrArg (fun z => v a ≫ z) (Category.assoc _ _ _).symm
        _ = pV a := congrArg (fun z => v a ≫ z ≫ s) hmP
    have hd := hds (ds.get a) (List.get_mem ds a)
    obtain ⟨hFound,hFactor⟩ := hContrib (ds.get a).1
    obtain ⟨i,hi⟩ := hFound
    obtain ⟨j,hj,hjf,_⟩ := hFactor i hi
    refine ⟨inferInstance,inferInstance,hd.1,inferInstance,hBase,hd.2,⟨i,j,hj,hjf⟩,fun i h => ?_⟩
    have hi' : fV a (genericPoint (V a)) ∈ (I i).support := h ⟨genericPoint (V a),rfl⟩
    obtain ⟨j',hj',hjf',_⟩ := hFactor i hi'
    exact ⟨j',hj',hjf'⟩
  have hRead (a : Fin ds.length) (L : InvertibleSheaf X) :
      centralReducedComponentDegree kD ((InvertibleSheaf.pullback jC).obj
        ((InvertibleSheaf.pullback W.subschemeι).obj ((InvertibleSheaf.pullback jD).obj L))) (ds.get a).1 =
        (letI : (V a).Over (Spec (CommRingCat.of k)) := ⟨pV a⟩
         intersectionNumber k (fV a) (LineBundleClass.pullback jR₀ (LineBundleClass.mk L))) := by
    obtain ⟨hFound,hFactor⟩ := hContrib (ds.get a).1
    obtain ⟨i,hi⟩ := hFound
    obtain ⟨j,hj,hjf,hRead⟩ := hFactor i hi
    calc
      _ = _ := hRead L
      _ = _ := by
        rw [intersectionNumber_def,intersectionNumber_def,LineBundleClass.pullback_comp,hjf]
        rfl
  have hInput :=
    @BiranII.NativeOriginalTraitGenericClosureInputDegree.actual_native_original_trait_generic_closure_input_degree
      D E _ _ _ _ _ _ X_D _ _ _ pE q₀ J Jη hInt (hDimI.trans_le hDim) hId hp
  refine ⟨ds.length,V,pV,fV,n,hFacts,fun L => ?_⟩
  let Ld := (InvertibleSheaf.pullback jD).obj L
  have hL : LineBundleClass.mk Ld = LineBundleClass.pullback jD (LineBundleClass.mk L) :=
    (LineBundleClass.pullback_mk jD L).symm
  let term (d : irreducibleComponents C₀ × ℕ) :=
    (d.2 : ℤ) * centralReducedComponentDegree kD ((InvertibleSheaf.pullback jC).obj
      ((InvertibleSheaf.pullback W.subschemeι).obj Ld)) d.1
  calc
    _ = intersectionNumber E (J.subschemeι ≫ (q₀.hom ≫ jη ≫ jD)) (LineBundleClass.mk L) :=
      congrArg (fun z => intersectionNumber E (J.subschemeι ≫ z) (LineBundleClass.mk L)) hX.symm
    _ = intersectionNumber E (J.subschemeι ≫ q₀.hom ≫ jη) (LineBundleClass.mk Ld) := by
      simp only [intersectionNumber_def,hL,LineBundleClass.pullback_comp,Category.assoc]
    _ = originalFibreDegree ((InvertibleSheaf.pullback W.subschemeι).obj Ld) p := hInput Ld
    _ = (ds.map term).sum := hDegree Ld
    _ = ((List.ofFn (fun a : Fin ds.length => ds.get a)).map term).sum :=
      congrArg (fun l => (l.map term).sum) (List.ofFn_get ds).symm
    _ = ∑ a : Fin ds.length, term (ds.get a) := by
      rw [List.map_ofFn,List.sum_ofFn]
      rfl
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact congrArg (fun z : ℤ => (n a : ℤ) * z) (hRead a L)

end
end BiranII.NativeOriginalTraitFiniteSpecializationCycle
