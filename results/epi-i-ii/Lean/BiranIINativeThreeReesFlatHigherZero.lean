import BiranIINativeThreeReesStructureAcyclic
import BiranIISecondRelativeReesProperCore
import BiranIINativeFlatReesCanonicalProjection
import EPIActualPullbackOpenFrame
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-! The exact positive-cohomology conjunct of the original flat
origin Rees chart comparison. This uses the actual FlatBaseChange
provider and literal canonical flat Rees Cartesian square; no H⁰
comparison or faithful flatness is needed. -/
namespace BiranII.OriginalFirstMarkedFlatReesAcyclic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeThreeReesLaurentFraction BiranII.NativeThreeReesStructureSections
open BiranII.NativeThreeReesStructureAcyclic BiranII.NativeFlatReesCanonicalProjection
open BiranII.SecondRelativeReesProperCore
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

/-- This is the true canonical flat Rees projection over the literal
three-coordinate polynomial origin. The argument only extends zero
cohomology by flat scalars; faithful flatness is not used. -/
theorem actual_native_three_rees_flat_extension_higher_zero
    (k C : Type u) [Field k] [CommRing C]
    (r : base k →+* C) (hr : r.Flat) :
    let J := (origin k).map r
    let G := reesAlgebra.grade J
    ∀ n : ℕ, Subsingleton (Cohomology (SheafOfModules.unit (Proj G).ringCatSheaf) (n+1)) := by
  intro J G
  let _ : Algebra (base k) C := r.toAlgebra
  let _ : Module.Flat (base k) C := hr
  let X := Proj (grade k)
  let Y := Proj G
  let p : X ⟶ Spec (CommRingCat.of (base k)) := Proj.toSpecCoeff (grade k)
  let q : Y ⟶ Spec (CommRingCat.of C) := Proj.toSpecCoeff G
  let a : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of (base k)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (base k) C))
  let g : Y ⟶ X := Proj.map
    (nativeFlatReesScalarGradedMap (S := C) (origin k))
    (nativeFlatReesScalarGradedIrrelevant (S := C) (origin k))
  have H : IsPullback g q p a :=
    actual_native_flat_rees_canonical_projection_cartesian (S := C) (origin k)
  let _ : IsProper p := second_rees_toSpecCoeff_isProper_of_fg
    (origin k) (MvPolynomial.fg_idealOfVars (Fin 3) k)
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated p
  intro n
  let _ : X.Over (Spec (CommRingCat.of (base k))) := ⟨p⟩
  let _ : Y.Over (Spec (CommRingCat.of C)) := ⟨q⟩
  let M := SheafOfModules.unit X.ringCatSheaf
  let _ : M.IsQuasicoherent := TauCeti.AlgebraicGeometry.isQuasicoherent_structureSheaf X
  let _ : Subsingleton (Cohomology M (n+1)) :=
    actual_native_three_rees_unit_higher_zero k n
  let e := TauCeti.AlgebraicGeometry.cohomologyBaseChangeLinearEquiv H M (n+1)
  have h : Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) (n+1)) :=
    e.toEquiv.subsingleton_congr.mp inferInstance
  exact (Scheme.Modules.subsingleton_cohomology_congr
    (EPI.ActualPullbackOpenFrame.pullbackUnitIso g) (n+1)).mp h

end
end BiranII.OriginalFirstMarkedFlatReesAcyclic
