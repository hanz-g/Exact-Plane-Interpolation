import BiranIINativeOriginalGenericClosureDegree
import BiranIINativeCentralCycleEffectiveDegree

/-! Paper II Proposition 2.1: on the actual schematic closure of one
given integral generic curve, specialize to the literal residue fibre
and its effective central one-cycle. All multiplicities are fixed
before testing any actual line on the original proper family. -/
namespace BiranII.NativeOriginalClosureEffectiveCycle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open BiranII.NativeOriginalGenericCurveClosure BiranII.NativeOriginalFlatCurveDegree
open BiranII.NativeOriginalGenericClosureDegree BiranII.NativeCentralCycleComponentRoster
open BiranII.NativeCentralCycleEffectiveDegree
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Actual residue-fibre degree conservation with a positive integral
list of genuine one-dimensional reduced components of the same
schematic closure. The given curve lies on the original generic
fibre, and the native ideal and all line pullbacks are unchanged. -/
theorem actual_native_original_closure_effective_cycle
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of R))]
    [IsProper (X ↘ Spec (CommRingCat.of R))]
    (I : (pullback (X ↘ Spec (CommRingCat.of R))
      ((Spec (CommRingCat.of R)).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of R))))).IdealSheafData)
    [IsIntegral I.subscheme] (hI : topologicalKrullDim I.subscheme ≤ 1)
    (p q : PrimeSpectrum R) (hpq : p ≤ q) :
    let r := X ↘ Spec (CommRingCat.of R)
    let τ := (Spec (CommRingCat.of R)).fromSpecStalk (genericPoint (Spec (CommRingCat.of R)))
    let j := pullback.fst r τ
    let J := I.map j
    let g := J.subschemeι ≫ r
    letI : J.subscheme.Over (Spec (CommRingCat.of R)) := ⟨g⟩
    let a := Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))
    let C := pullback g a
    let jC := pullback.fst g a
    letI : C.Over (Spec (CommRingCat.of q.asIdeal.ResidueField)) := ⟨pullback.snd g a⟩
    ∃ ds : List (irreducibleComponents C × ℕ),
      (∀ d ∈ ds, topologicalKrullDim (originalReducedComponentIdeal C d.1).subscheme = 1 ∧
        0 < d.2) ∧
      ∀ L : InvertibleSheaf X,
        originalFibreDegree ((InvertibleSheaf.pullback J.subschemeι).obj L) p =
          (ds.map (fun d => (d.2 : ℤ) * centralReducedComponentDegree q.asIdeal.ResidueField
            ((InvertibleSheaf.pullback jC).obj ((InvertibleSheaf.pullback J.subschemeι).obj L))
            d.1)).sum := by
  intro r τ j J g
  let _ : J.subscheme.Over (Spec (CommRingCat.of R)) := ⟨g⟩
  let a := Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))
  let C := pullback g a
  let jC := pullback.fst g a
  let _ : C.Over (Spec (CommRingCat.of q.asIdeal.ResidueField)) := ⟨pullback.snd g a⟩
  let S := Spec (CommRingCat.of R)
  let _ : IsProper r := inferInstanceAs (IsProper (X ↘ Spec (CommRingCat.of R)))
  let _ : IsIntegral S := inferInstanceAs (IsIntegral (Spec (CommRingCat.of R)))
  let _ : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of R)))
  let _ : IsNormalScheme S := inferInstanceAs (IsNormalScheme (Spec (CommRingCat.of R)))
  have hSdim : topologicalKrullDim S ≤ 1 := by
    change topologicalKrullDim (Spec (CommRingCat.of R)) ≤ 1
    rw [topologicalKrullDim_Spec,IsDiscreteValuationRing.ringKrullDim_eq_one]
  let _ : ∀ y : CodimensionOnePoint S, IsDiscreteValuationRing (S.presheaf.stalk (y : S)) :=
    fun y => IsNormalScheme.isDiscreteValuationRing_stalk (y : S) y.property
  have hVal (s : S) : ValuationRing (S.presheaf.stalk s) :=
    TauCeti.AlgebraicGeometry.Scheme.valuationRing_stalk_of_topologicalKrullDim_le_one hSdim s
  obtain ⟨_,hFlat,hProper,_,_,_,_⟩ := actual_native_original_generic_integral_closure hVal r I
  let _ : Flat g := hFlat
  let _ : IsProper g := hProper
  obtain ⟨hDim,_,hConst⟩ := actual_native_original_generic_closure_degree (R := R) I hI
  let _ : RelativeDimensionLE 1 g :=
    (relativeDimensionLE_iff_topologicalKrullDim_preimage_genericPoint_le g).mpr hDim
  let _ : RelativeDimensionLE 1 (pullback.snd g a) := inferInstance
  let _ : IsProper (C ↘ Spec (CommRingCat.of q.asIdeal.ResidueField)) :=
    inferInstanceAs (IsProper (pullback.snd g a))
  have hC : topologicalKrullDim C ≤ 1 :=
    (relativeDimensionLE_iff_of_field (pullback.snd g a)).mp inferInstance
  obtain ⟨ds,hds,heq⟩ :=
    actual_native_central_cycle_effective_degree q.asIdeal.ResidueField hC
  refine ⟨ds,hds,fun L => ?_⟩
  let K := (InvertibleSheaf.pullback J.subschemeι).obj L
  let KC := (InvertibleSheaf.pullback jC).obj K
  have hEq : KC.eulerDegree q.asIdeal.ResidueField =
      (ds.map (fun d => (d.2 : ℤ) * centralReducedComponentDegree q.asIdeal.ResidueField
        KC d.1)).sum := heq KC
  exact (hConst L p q hpq).trans hEq

end
end BiranII.NativeOriginalClosureEffectiveCycle
