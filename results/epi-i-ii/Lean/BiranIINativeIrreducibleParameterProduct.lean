import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-! The parameter schemes in the arbitrary algebraic-family clause of
II Lemma 2.5 need not be affine. Over the original algebraically closed
field, actual products of the irreducible parameter factors are
irreducible. The official affine geometric irreducibility theorem
extends by one actual nonempty dense affine open; no polynomial chart
is required for the whole parameter scheme. -/
namespace BiranII.NativeIrreducibleParameterProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- An actual irreducible scheme over a separably closed field is
geometrically irreducible, without an affineness assumption. -/
theorem actual_native_irreducible_parameter_geometricallyIrreducible
    {k : Type u} [Field k] [IsSepClosed k] {X : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Spec (CommRingCat.of k)) : GeometricallyIrreducible f := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let i := hU.fromSpec
  have hRange : Set.range i = (U : Set X) := hU.range_fromSpec
  have hx' : x ∈ Set.range i := by
    rw [hRange]
    exact hx
  obtain ⟨y,_hy⟩ := hx'
  let _ : Nonempty (Spec Γ(X,U)) := ⟨y⟩
  let _ : IsOpenImmersion i := hU.isOpenImmersion_fromSpec
  let _ : IrreducibleSpace (PrimeSpectrum (Γ(X,U))) := i.isOpenEmbedding.irreducibleSpace
  let _ : IsDominant i := ⟨by
    change Dense (Set.range i)
    rw [hRange]
    exact U.isOpen.dense ⟨x,hx⟩⟩
  let _ : GeometricallyIrreducible (i ≫ f) :=
    TauCeti.AlgebraicGeometry.geometricallyIrreducible_Spec_of_isSepClosed
      (K := k) (A := Γ(X,U)) (g := i ≫ f)
  exact GeometricallyIrreducible.of_comp_isDominant i f

/-- The actual product of two irreducible parameter factors over the
same separably closed field is irreducible, including nonaffine
factors. This is the binary step for finite independent parameters. -/
theorem actual_native_irreducible_parameter_pullback
    {k : Type u} [Field k] [IsSepClosed k] {X Y : Scheme.{u}}
    [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ Spec (CommRingCat.of k)) :
    IrreducibleSpace (pullback f g : Scheme.{u}) := by
  let _ : GeometricallyIrreducible f :=
    actual_native_irreducible_parameter_geometricallyIrreducible f
  let _ : UniversallyOpen f := inferInstance
  infer_instance

end
end BiranII.NativeIrreducibleParameterProduct
