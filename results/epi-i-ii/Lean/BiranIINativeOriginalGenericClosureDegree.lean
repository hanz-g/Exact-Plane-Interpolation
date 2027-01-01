import BiranIIActualOriginalGenericCurveClosure
import BiranIINativeOriginalFlatCurveDegree
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! Paper II Proposition 2.1: for the actual schematic closure of one
given integral generic curve on the original proper family over a DVR,
the dimension hypothesis of the actual degree conservation theorem
follows from the original generic curve. The two proofs use the same
ideal J and the same native Cartesian square. -/
namespace BiranII.NativeOriginalGenericClosureDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open BiranII.NativeOriginalGenericCurveClosure BiranII.NativeOriginalFlatCurveDegree
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- The original generic curve closure has actual generic fibre
dimension at most one, and every original line has constant
residue-fibre degree on that same closure. No dimension assumption on
its possibly nonreduced closed fibre is needed. -/
theorem actual_native_original_generic_closure_degree
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of R))]
    [IsProper (X ↘ Spec (CommRingCat.of R))]
    (I : (pullback (X ↘ Spec (CommRingCat.of R))
      ((Spec (CommRingCat.of R)).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of R))))).IdealSheafData)
    [IsIntegral I.subscheme] (hI : topologicalKrullDim I.subscheme ≤ 1) :
    let r := X ↘ Spec (CommRingCat.of R)
    let τ := (Spec (CommRingCat.of R)).fromSpecStalk (genericPoint (Spec (CommRingCat.of R)))
    let j := pullback.fst r τ
    let J := I.map j
    let v := subschemeMap I J j (le_rfl : J ≤ I.map j)
    let g := J.subschemeι ≫ r
    letI : J.subscheme.Over (Spec (CommRingCat.of R)) := ⟨g⟩
    topologicalKrullDim (g ⁻¹' {genericPoint (Spec (CommRingCat.of R))}) ≤ 1 ∧
    IsPullback v (I.subschemeι ≫ pullback.snd r τ) g τ ∧
    ∀ L : InvertibleSheaf X, ∀ p q : PrimeSpectrum R, p ≤ q →
      originalFibreDegree ((InvertibleSheaf.pullback J.subschemeι).obj L) p =
        originalFibreDegree ((InvertibleSheaf.pullback J.subschemeι).obj L) q := by
  intro r τ j J v g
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
  obtain ⟨_hJ,hFlat,hProper,_hSurj,_hComap,hPB,_hv⟩ :=
    actual_native_original_generic_integral_closure hVal r I
  have hPB' : IsPullback v (I.subschemeι ≫ pullback.snd r τ) g τ := hPB
  let _ : IsPreimmersion τ := inferInstanceAs (IsPreimmersion
    ((Spec (CommRingCat.of R)).fromSpecStalk (genericPoint (Spec (CommRingCat.of R)))))
  let _ : IsPreimmersion v := MorphismProperty.of_isPullback hPB'.flip inferInstance
  have hτ : Set.range τ = {genericPoint S} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      have hz : z = closedPoint (S.presheaf.stalk (genericPoint S)) :=
        Subsingleton.elim (α := PrimeSpectrum S.functionField) _ _
      rw [hz]
      change S.fromSpecStalk (genericPoint S)
        (closedPoint (S.presheaf.stalk (genericPoint S))) ∈ {genericPoint S}
      rw [Scheme.fromSpecStalk_closedPoint]
      exact Set.mem_singleton _
    · intro hx
      refine ⟨closedPoint (S.presheaf.stalk (genericPoint S)),?_⟩
      exact Scheme.fromSpecStalk_closedPoint.trans (Set.mem_singleton_iff.mp hx).symm
  have hDim : topologicalKrullDim (g ⁻¹' {genericPoint S}) ≤ 1 := by
    rw [← hτ, ← Scheme.Pullback.range_fst_of_isPullback hPB',
      topologicalKrullDim_range_of_isPreimmersion v]
    exact hI
  let _ : J.subscheme.Over (Spec (CommRingCat.of R)) := ⟨g⟩
  let _ : IsProper (J.subscheme ↘ Spec (CommRingCat.of R)) := hProper
  let _ : Flat (J.subscheme ↘ Spec (CommRingCat.of R)) := hFlat
  refine ⟨hDim,hPB',fun L => ?_⟩
  exact actual_native_original_flat_curve_degree_specializes
    ((InvertibleSheaf.pullback J.subschemeι).obj L) hDim

end
end BiranII.NativeOriginalGenericClosureDegree
