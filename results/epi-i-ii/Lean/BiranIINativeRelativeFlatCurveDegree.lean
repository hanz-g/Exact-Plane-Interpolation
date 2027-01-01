import BiranIINativeOriginalFlatCurveDegree

/-! The proper-flat Euler degree comparison now on an arbitrary
Noetherian affine base supporting an actual relative curve family.
Only the actual relative dimension bound is used; no valuation
ring or integral/reduced fibre is required. This is the local
degree-constancy interface on the original Hilbert family, valid
for every native invertible sheaf, in particular the pullbacks
of all ambient tautological line classes. -/
namespace BiranII.NativeRelativeFlatCurveDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeProperFlatLineFibreComparison
open BiranII.NativeProperCoherentDimensionVanishing
open BiranII.NativeOriginalFlatCurveDegree
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of R))]

theorem actual_native_proper_flat_relative_curve_degree_locallyConstant
    [IsNoetherianRing R]
    [IsProper (X ↘ Spec (CommRingCat.of R))]
    [Flat (X ↘ Spec (CommRingCat.of R))]
    [RelativeDimensionLE 1 (X ↘ Spec (CommRingCat.of R))]
    (L : InvertibleSheaf X) :
    IsLocallyConstant (originalFibreDegree (R := R) (X := X) L) ∧
    ∀ p q : PrimeSpectrum R, p ≤ q → originalFibreDegree (R := R) (X := X) L p = originalFibreDegree (R := R) (X := X) L q := by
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
      hd.trans_lt (by exact_mod_cast (show (1:ℕ) < n by omega))
    change Subsingleton (Cohomology W n)
    exact actual_native_proper_coherent_dimension_vanishing
      (k := p.asIdeal.ResidueField) (X := Z) W n hn'
  have hχ (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M) :=
    (actual_native_proper_flat_invertible_fibre_invariants (R := R) (X := X) M hM).2.2.2
      2 (hVan M hM)
  have hRead (p : PrimeSpectrum R) :
      originalFibreDegree (R := R) (X := X) L p =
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
  have hCL := hχ L.obj L.property
  have hC₀ := hχ (InvertibleSheaf.trivial X).obj (InvertibleSheaf.trivial X).property
  refine ⟨?_,?_⟩
  · have he : originalFibreDegree (R := R) (X := X) L = fun p =>
        BiranII.NativeFlatFiberComparison.chi L.obj p 2 -
          BiranII.NativeFlatFiberComparison.chi (InvertibleSheaf.trivial X).obj p 2 :=
      funext hRead
    rw [he]
    exact hCL.1.comp₂ hC₀.1 (· - ·)
  · intro p q hpq
    rw [hRead p,hRead q,hCL.2 p q hpq,hC₀.2 p q hpq]

end
end BiranII.NativeRelativeFlatCurveDegree
