import BiranIIOriginalAffineFactorOpen

/-! Rigid actual scalar bridges: the schemes, plane projections, ground
maps and actual opens are explicit arguments, not a reducible nested
blowup telescope. Pasting the two actual Cartesian squares and affine
readbacks preserves exactly their actual arrows and opens. -/
namespace BiranII.OriginalMovingScalarTower
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion

structure ScalarBridge {k L : Type u} [Field k] [CharZero k] [Field L] [CharZero L]
    [Algebra k L] {X Y : Scheme.{u}}
    (β : X ⟶ originalPlane k) (β' : Y ⟶ originalPlane L)
    (g : X ⟶ Spec (CommRingCat.of k)) (g' : Y ⟶ Spec (CommRingCat.of L))
    (U : X.Opens) (U' : Y.Opens) where
  planeProj : originalPlane L ⟶ originalPlane k
  surfaceProj : Y ⟶ X
  planeCartesian : IsPullback planeProj (Proj.toSpecCoeff (grade L)) (Proj.toSpecCoeff (grade k))
    (Spec.map (CommRingCat.ofHom (algebraMap k L)))
  surfaceCartesian : IsPullback surfaceProj g' g
    (Spec.map (CommRingCat.ofHom (algebraMap k L)))
  betaComm : surfaceProj ≫ β = β' ≫ planeProj
  affineComm : parameterization L ≫ planeProj =
    Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k L) :
      MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) L)) ≫ parameterization k
  openPullback : U' = surfaceProj ⁻¹ᵁ U

private theorem scalarSpecComp (k L M : Type u) [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M] :
    Spec.map (CommRingCat.ofHom (algebraMap L M)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) =
      Spec.map (CommRingCat.ofHom (algebraMap k M)) := by
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,← IsScalarTower.algebraMap_eq k L M]

private theorem scalarAffineSpecComp (k L M : Type u) [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M] :
    Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap L M) :
      MvPolynomial (Fin 2) L →+* MvPolynomial (Fin 2) M)) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k L) :
        MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) L)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k M) :
        MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) M)) := by
  have he : (MvPolynomial.map (algebraMap L M) :
      MvPolynomial (Fin 2) L →+* MvPolynomial (Fin 2) M).comp
        (MvPolynomial.map (algebraMap k L)) = MvPolynomial.map (algebraMap k M) := by
    apply RingHom.ext
    intro f
    change MvPolynomial.map (algebraMap L M) (MvPolynomial.map (algebraMap k L) f) = _
    rw [MvPolynomial.map_map,← IsScalarTower.algebraMap_eq k L M]
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,he]

/-- Actual scalar bridges compose with every original diagram kept literal. -/
def ScalarBridge.comp
    {k L M : Type u} [Field k] [CharZero k] [Field L] [CharZero L] [Field M] [CharZero M]
    [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M]
    {X Y Z : Scheme.{u}}
    {β : X ⟶ originalPlane k} {β' : Y ⟶ originalPlane L} {β'' : Z ⟶ originalPlane M}
    {g : X ⟶ Spec (CommRingCat.of k)} {g' : Y ⟶ Spec (CommRingCat.of L)}
    {g'' : Z ⟶ Spec (CommRingCat.of M)}
    {U : X.Opens} {U' : Y.Opens} {U'' : Z.Opens}
    (a : ScalarBridge (k:=k) (L:=L) β β' g g' U U')
    (b : ScalarBridge (k:=L) (L:=M) β' β'' g' g'' U' U'') :
    ScalarBridge (k:=k) (L:=M) β β'' g g'' U U'' where
  planeProj := b.planeProj ≫ a.planeProj
  surfaceProj := b.surfaceProj ≫ a.surfaceProj
  planeCartesian := by
    rw [← scalarSpecComp k L M]
    exact b.planeCartesian.paste_horiz a.planeCartesian
  surfaceCartesian := by
    rw [← scalarSpecComp k L M]
    exact b.surfaceCartesian.paste_horiz a.surfaceCartesian
  betaComm := by
    rw [Category.assoc,a.betaComm,← Category.assoc,b.betaComm,Category.assoc]
  affineComm := by
    rw [← Category.assoc,b.affineComm,Category.assoc,a.affineComm,← Category.assoc,
      scalarAffineSpecComp k L M]
  openPullback := by
    rw [Scheme.Hom.comp_preimage,← a.openPullback]
    exact b.openPullback

end
end BiranII.OriginalMovingScalarTower
