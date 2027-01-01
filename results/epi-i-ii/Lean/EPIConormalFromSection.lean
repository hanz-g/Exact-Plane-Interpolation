import EPIConormalRigidComparison
import EPIUnitQuotientPullback
import EPIConormalBoundaryComparison

/-! A restriction of the section obstruction sequence gives the desired
extension itself, with its specified end maps. The middle term is
the restriction of the fibre product, even for a non-flat pullback. -/
namespace EPI.ActualNormalConnecting.LineExtension
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} {A Q : X.Modules}
variable (D : ExtRow A Q) (a : unitLine X ⟶ Q) (g : Y ⟶ X) (L : InvertibleSheaf Y)


def FromPullback (r : (pullback g).obj A ≅ L.obj.dual) (R : Rows L) : Prop :=
  ∃ e : (pullback g).obj (D.along a).E ≅ (twist L).obj R.E,
    (pullback g).map (D.along a).i ≫ e.hom =
      (r.hom ≫ (unitor L).inv) ≫ (twist L).map R.i ∧
    e.hom ≫ (twist L).map R.p =
      (pullback g).map (D.along a).p ≫ quotientArrow g L

theorem from_class (r : (pullback g).obj A ≅ L.obj.dual) (R : Rows L)
    (h : FromPullback D a g L r R) :
    reduced D a g L r.hom = value L R := by
  obtain ⟨e,hi,hp⟩ := h
  exact comparison D a g L r.hom R e.hom hi hp

theorem from_pullback (r : (pullback g).obj A ≅ L.obj.dual) :
    ∃ R : Rows L, FromPullback D a g L r R ∧ reduced D a g L r.hom = value L R := by
  let S := (D.along a).sc.map (pullback g)
  have hS : S.ShortExact := pull_exact (D.along a) g
  let α : S.X₁ ≅ (twist L).obj (unitLine Y) := r ≪≫ (unitor L).symm
  let β : S.X₃ ≅ (twist L).obj L.obj := pullbackObjUnitIso g ≪≫ trivialization L
  obtain ⟨R,e,hi,hp⟩ := untwist L.tensorRightDualEquivalence S
    (A := unitLine Y) (B := L.obj) α β hS
  have hR : FromPullback D a g L r R := ⟨e,hi,hp⟩
  exact ⟨R,hR,from_class D a g L r R hR⟩

theorem unique_from_pullback (r : (pullback g).obj A ≅ L.obj.dual)
    (z : Subsingleton (Cohomology L.obj.dual 0))
    {R S : Rows L} (hR : FromPullback D a g L r R) (hS : FromPullback D a g L r S) :
    ∃! e, R.Fixed S e := by
  apply (R.fixed_iff S (rigid L z)).mpr
  exact (same_iff L R S).mpr ((from_class D a g L r R hR).symm.trans
    (from_class D a g L r S hS))

end
end EPI.ActualNormalConnecting.LineExtension
