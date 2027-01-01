import BiranIIOriginalProperMatchingAlongCurve

namespace BiranII.OriginalProperMatchingAlongCurve.LiteralAudit
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFlatFiberComparison BiranII.NativeProperSurfaceFibreHigherVanishing
open BiranII.NativeProperFlatLineFibreComparison
open BiranII.NativeProperFiniteUnionMatchingEuler BiranII.NativeBinaryCurveMatchingKernel
open BiranII.NativeFiniteUnionComponentCohomology
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] nativeClosedIdealActualGround


theorem literal_actual_original_proper_matching_along_curve
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of R))]
    [IsProper (X ↘ Spec (CommRingCat.of R))] [RelativeDimensionLE 2 (X ↘ Spec (CommRingCat.of R))]
    [Flat (X ↘ Spec (CommRingCat.of R))]
    (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M)
    (p q : PrimeSpectrum R) (hpq : p ≤ q)
    (I J : (pullback (X ↘ Spec (CommRingCat.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))).IdealSheafData)
    (hWhole : I ⊓ J = ⊥)
    (hTwo : Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (CommRingCat.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 2) = 0)
    (hMatch :
      let a := Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))
      let Z := pullback (X ↘ Spec (CommRingCat.of R)) a
      let _ : Z.Over (Spec (CommRingCat.of q.asIdeal.ResidueField)) :=
        ⟨pullback.snd (X ↘ Spec (CommRingCat.of R)) a⟩
      let V := (Scheme.Modules.pullback (pullback.fst (X ↘ Spec (CommRingCat.of R)) a)).obj M
      Module.finrank q.asIdeal.ResidueField
        (LinearMap.ker (nativeBinaryClosedLineDifference q.asIdeal.ResidueField I J V)) =
      Int.toNat
        ((∑ n ∈ Finset.range 3,(-1 : ℤ)^n *
            (Module.finrank q.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj V) n) : ℤ)) +
         (∑ n ∈ Finset.range 3,(-1 : ℤ)^n *
            (Module.finrank q.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback J.subschemeι).obj V) n) : ℤ)) -
         (∑ n ∈ Finset.range 3,(-1 : ℤ)^n *
            (Module.finrank q.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback (I ⊔ J).subschemeι).obj V) n) : ℤ)))) :
    let a := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
    let Z := pullback (X ↘ Spec (CommRingCat.of R)) a
    let _ : Z.Over (Spec (CommRingCat.of p.asIdeal.ResidueField)) :=
      ⟨pullback.snd (X ↘ Spec (CommRingCat.of R)) a⟩
    let W := (Scheme.Modules.pullback (pullback.fst (X ↘ Spec (CommRingCat.of R)) a)).obj M
    Module.finrank p.asIdeal.ResidueField Γ(W,⊤) =
      Int.toNat (∑ n ∈ Finset.range 3,(-1 : ℤ)^n *
        (Module.finrank p.asIdeal.ResidueField (Cohomology W n) : ℤ)) :=
  actual_original_proper_matching_along_curve (R := R) (X := X) M hM p q hpq I J hWhole hTwo hMatch

end
end BiranII.OriginalProperMatchingAlongCurve.LiteralAudit
