import BiranIISecondGraphNativeTwoOpenCover

/-! Only the original homogeneous degree-one Rees geometry: the
two pivots cover, and both opens and their actual intersection are
affine. No module/row telescope. -/
open AlgebraicGeometry
open BiranII.SecondGraphNativeTwoOpenCover
open scoped AlgebraicGeometry
namespace BiranII.NativeMarkedReesGeometry
universe u
set_option autoImplicit false

theorem actual_native_marked_rees_geometry
    {R : Type u} [CommRing R] (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) :
    let G := reesAlgebra.grade J
    let x := reesAlgebra.monomialDegreeOne ha
    let y := reesAlgebra.monomialDegreeOne hb
    let U := Proj.basicOpen G x
    let V := Proj.basicOpen G y
    U ⊔ V = ⊤ ∧ IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen (U ⊓ V) := by
  intro G x y U V
  have hx : x ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade ha
  have hy : y ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade hb
  have hxy : x*y ∈ G (1+1) := SetLike.mul_mem_graded hx hy
  have hO : Proj.basicOpen G (x*y) = U ⊓ V := Proj.basicOpen_mul G x y
  have hOAff : IsAffineOpen (Proj.basicOpen G (x*y)) :=
    Proj.isAffineOpen_basicOpen G (x*y) hxy (by decide)
  exact ⟨native_graph_named_pivots_cover J ha hb hJ,
    Proj.isAffineOpen_basicOpen G x hx Nat.one_pos,
    Proj.isAffineOpen_basicOpen G y hy Nat.one_pos,
    (congrArg IsAffineOpen hO).mp hOAff⟩

end BiranII.NativeMarkedReesGeometry
