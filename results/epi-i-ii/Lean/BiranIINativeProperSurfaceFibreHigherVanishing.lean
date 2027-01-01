import BiranIINativeProperCoherentDimensionVanishing
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-! The actual proper residue-field surface fibre and every actual
closed restriction have no coherent line cohomology above degree two.
The bounded relative dimension is the dimension of the given family
of surfaces, with no smoothness or projectivity assumption on the
central fibre or total space. -/
namespace BiranII.NativeProperSurfaceFibreHigherVanishing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeProperCoherentDimensionVanishing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_proper_surface_fibre_higher_zero
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of R))]
    [IsProper (X ↘ Spec (CommRingCat.of R))]
    [RelativeDimensionLE 2 (X ↘ Spec (CommRingCat.of R))]
    (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M)
    (p : PrimeSpectrum R) (n : ℕ) (hn : 3 ≤ n) :
    let a := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
    let Z := pullback (X ↘ Spec (CommRingCat.of R)) a
    let W := (Scheme.Modules.pullback (pullback.fst (X ↘ Spec (CommRingCat.of R)) a)).obj M
    Subsingleton (Cohomology W n) ∧
      ∀ A : Z.IdealSheafData,
        Subsingleton (Cohomology ((Scheme.Modules.pullback A.subschemeι).obj W) n) := by
  dsimp only
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := hM
  let a := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  let Z := pullback (X ↘ Spec (CommRingCat.of R)) a
  let r := pullback.snd (X ↘ Spec (CommRingCat.of R)) a
  let j := pullback.fst (X ↘ Spec (CommRingCat.of R)) a
  let W := (Scheme.Modules.pullback j).obj M
  let _ : Z.Over (Spec (CommRingCat.of p.asIdeal.ResidueField)) := ⟨r⟩
  let _ : IsProper (Z ↘ Spec (CommRingCat.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (IsProper r)
  let _ : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of R)) := inferInstance
  let _ : RelativeDimensionLE 2 r := inferInstanceAs
    (RelativeDimensionLE 2 (pullback.snd (X ↘ Spec (CommRingCat.of R)) a))
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z W := inferInstance
  let _ : W.IsFinitePresentation := inferInstance
  have hDim : topologicalKrullDim Z ≤ 2 :=
    (relativeDimensionLE_iff_of_field r).mp inferInstance
  have hGt : topologicalKrullDim Z < n :=
    hDim.trans_lt (by exact_mod_cast (show (2 : ℕ) < n by omega))
  change Subsingleton (Cohomology W n) ∧
    ∀ A : Z.IdealSheafData,
      Subsingleton (Cohomology ((Scheme.Modules.pullback A.subschemeι).obj W) n)
  refine ⟨actual_native_proper_coherent_dimension_vanishing
    (k := p.asIdeal.ResidueField) (X := Z) W n hGt, fun A => ?_⟩
  let _ : A.subscheme.Over (Spec (CommRingCat.of p.asIdeal.ResidueField)) :=
    ⟨A.subschemeι ≫ r⟩
  let _ : IsProper (A.subscheme ↘ Spec (CommRingCat.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (IsProper (A.subschemeι ≫ r))
  let L := (Scheme.Modules.pullback A.subschemeι).obj W
  let _ : L.IsFinitePresentation := inferInstance
  have hA : topologicalKrullDim A.subscheme ≤ topologicalKrullDim Z :=
    A.subschemeι.isEmbedding.isInducing.topologicalKrullDim_le
  exact actual_native_proper_coherent_dimension_vanishing
    (k := p.asIdeal.ResidueField) (X := A.subscheme) L n (hA.trans_lt hGt)

end
end BiranII.NativeProperSurfaceFibreHigherVanishing
