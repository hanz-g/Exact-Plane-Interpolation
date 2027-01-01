import TauCeti.AlgebraicGeometry.Curves.Differentials
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import EPIEllipticExtensionUnique

/-! A smooth proper geometrically connected genus-one curve has trivial canonical line, without a chosen point. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules} {F : X.Modules ≌ X.Modules}
open TauCeti.AlgebraicGeometry
variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))]


theorem differential_iso (h : X.genus K = 1) : Nonempty (X.relativeDifferentials K ≅ unitLine X) := by
  have hi := InvertibleSheaf.high_degree_hypotheses_of_smooth (k:=K) (X:=X)
  let _ := hi.choose
  let L := InvertibleSheaf.relativeDifferentials K X
  have d : Module.finrank K (Cohomology L.obj 0) = 1 := by
    unfold L
    rw [InvertibleSheaf.relativeDifferentials_obj,finrank_cohomology_zero_relativeDifferentials_of_smooth,h]
  have dim := (topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (X ↘ Spec (.of K)) (n:=1)).le
  have : RelativeDimensionLE 1 (X ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr dim
  have n := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank K (Cohomology L.obj 0) by omega)
  obtain ⟨x,z⟩ := exists_ne (0 : Cohomology L.obj 0)
  let e := cohomologyZeroEquiv L.obj
  have nz : e x ≠ 0 := (map_ne_zero_iff e e.injective).mpr z
  have b : InvertibleSheaf.eulerDegree K L = 0 := by
    unfold L
    rw [eulerDegree_relativeDifferentials_of_smooth,h]
    norm_num
  have := finiteDimensional_cohomology_zero_trivial_of_universallyClosed K X
  obtain ⟨i⟩ := LineBundleClass.mk_eq_one_iff.mp
    ((InvertibleSheaf.eulerDegree_eq_zero_iff_of_ne_zero K L _ nz).mp b)
  exact ⟨(eqToIso (InvertibleSheaf.relativeDifferentials_obj K X).symm) ≪≫ i⟩

end
end EPI.ExtRow
