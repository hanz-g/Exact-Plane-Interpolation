import BiranIINativeProperFlatLineFibreComparison
import BiranIINativeProperCoherentDimensionVanishing
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.LineBundle.Degree

/-! Original Paper II Proposition 2.1: conservation of the degree
of an actual line bundle on a proper flat curve family over a
Noetherian valuation ring. Fibre dimension follows from the generic
fibre; the special fibre need not be integral or reduced. -/
namespace BiranII.NativeOriginalFlatCurveDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeProperFlatLineFibreComparison
open BiranII.NativeProperCoherentDimensionVanishing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of R))]

/-- The actual Euler degree of the restricted original line, on the
literal native residue-field pullback. -/
def originalFibreDegree (L : InvertibleSheaf X) (p : PrimeSpectrum R) : ℤ :=
  let a := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  let Z := pullback (X ↘ Spec (CommRingCat.of R)) a
  let j := pullback.fst (X ↘ Spec (CommRingCat.of R)) a
  letI : Z.Over (Spec (CommRingCat.of p.asIdeal.ResidueField)) :=
    ⟨pullback.snd (X ↘ Spec (CommRingCat.of R)) a⟩
  ((InvertibleSheaf.pullback j).obj L).eulerDegree p.asIdeal.ResidueField

/-- Degree conservation for the same actual line across any
specialization of base points on the original trait. Only the
generic fibre's dimension bound is an input. -/
theorem actual_native_original_flat_curve_degree_specializes
    [IsNoetherianRing R] [IsDomain R] [ValuationRing R]
    [IsProper (X ↘ Spec (CommRingCat.of R))]
    [Flat (X ↘ Spec (CommRingCat.of R))]
    (L : InvertibleSheaf X)
    (hDim : topologicalKrullDim
      ((X ↘ Spec (CommRingCat.of R)) ⁻¹' {genericPoint (Spec (CommRingCat.of R))}) ≤ 1) :
    ∀ p q : PrimeSpectrum R, p ≤ q → originalFibreDegree L p = originalFibreDegree L q := by
  let f : X ⟶ Spec (CommRingCat.of R) := X ↘ Spec (CommRingCat.of R)
  let _ : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (X ↘ Spec (CommRingCat.of R)))
  let _ : Flat f := inferInstanceAs (Flat (X ↘ Spec (CommRingCat.of R)))
  let hRel : RelativeDimensionLE 1 (X ↘ Spec (CommRingCat.of R)) :=
    (relativeDimensionLE_iff_topologicalKrullDim_preimage_genericPoint_le f).mpr hDim
  let _ : RelativeDimensionLE 1 (X ↘ Spec (CommRingCat.of R)) := hRel
  have hVan (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M)
      (p : PrimeSpectrum R) (n : ℕ) (hn : 2 ≤ n) :
      Subsingleton (Cohomology ((Scheme.Modules.pullback
        (pullback.fst (X ↘ Spec (CommRingCat.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n) := by
    let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := hM
    let a := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
    let Z := pullback (X ↘ Spec (CommRingCat.of R)) a
    let r := pullback.snd (X ↘ Spec (CommRingCat.of R)) a
    let j := pullback.fst (X ↘ Spec (CommRingCat.of R)) a
    let W := (Scheme.Modules.pullback j).obj M
    let _ : Z.Over (Spec (CommRingCat.of p.asIdeal.ResidueField)) := ⟨r⟩
    let _ : IsProper (Z ↘ Spec (CommRingCat.of p.asIdeal.ResidueField)) :=
      inferInstanceAs (IsProper r)
    let _ : RelativeDimensionLE 1 r := inferInstanceAs
      (RelativeDimensionLE 1 (pullback.snd (X ↘ Spec (CommRingCat.of R)) a))
    let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z W := inferInstance
    let _ : W.IsFinitePresentation := inferInstance
    have hd : topologicalKrullDim Z ≤ 1 :=
      (relativeDimensionLE_iff_of_field r).mp inferInstance
    have hn' : topologicalKrullDim Z < n :=
      hd.trans_lt (by exact_mod_cast (show (1 : ℕ) < n by omega))
    change Subsingleton (Cohomology W n)
    exact actual_native_proper_coherent_dimension_vanishing
      (k := p.asIdeal.ResidueField) (X := Z) W n hn'
  have hχ (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M) :=
    ((actual_native_proper_flat_invertible_fibre_invariants (R := R) (X := X) M hM).2.2.2
      2 (hVan M hM)).2
  have hRead (p : PrimeSpectrum R) :
      originalFibreDegree L p =
        BiranII.NativeFlatFiberComparison.chi L.obj p 2 -
          BiranII.NativeFlatFiberComparison.chi (InvertibleSheaf.trivial X).obj p 2 := by
    let a := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
    let Z := pullback (X ↘ Spec (CommRingCat.of R)) a
    let j := pullback.fst (X ↘ Spec (CommRingCat.of R)) a
    let _ : Z.Over (Spec (CommRingCat.of p.asIdeal.ResidueField)) :=
      ⟨pullback.snd (X ↘ Spec (CommRingCat.of R)) a⟩
    change ((InvertibleSheaf.pullback j).obj L).eulerDegree p.asIdeal.ResidueField =
      eulerCharBelow p.asIdeal.ResidueField Z ((Scheme.Modules.pullback j).obj L.obj) 2 -
      eulerCharBelow p.asIdeal.ResidueField Z
        ((Scheme.Modules.pullback j).obj (InvertibleSheaf.trivial X).obj) 2
    rw [InvertibleSheaf.eulerDegree_def]
    rw [InvertibleSheaf.pullback_obj_obj]
    rw [Scheme.Modules.eulerCharBelow_congr p.asIdeal.ResidueField
      (InvertibleSheaf.pullbackTrivialObjIso j) 2]
  intro p q hpq
  rw [hRead p, hRead q,
    hχ L.obj L.property p q hpq,
    hχ (InvertibleSheaf.trivial X).obj (InvertibleSheaf.trivial X).property p q hpq]

end
end BiranII.NativeOriginalFlatCurveDegree
