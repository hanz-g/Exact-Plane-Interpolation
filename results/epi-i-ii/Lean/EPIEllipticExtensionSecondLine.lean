import EPIEllipticExtensionPushSplit
import EPIEllipticExtensionRecoverMark

/-! An auxiliary line with neither morphisms to nor from the quotient yields a unique transverse projection. -/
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


theorem auxiliary_projection (h : X.genus K = 1) (R : ExtRow A B)
    (g : A ⟶ M) (s : unitLine X ≅ F.functor.obj B)
    [(F.functor.obj M).IsQuasicoherent]
    (m : Subsingleton (B ⟶ M)) (n : Subsingleton (M ⟶ B)) :
    ∃! l : R.E ⟶ M, R.i ≫ l = g := by
  have u : Subsingleton (F.functor.obj M ⟶ unitLine X) := by
    constructor
    intro a b
    apply (cancel_mono s.hom).mp
    rw [← F.functor.map_preimage (a ≫ s.hom),← F.functor.map_preimage (b ≫ s.hom)]
    exact congrArg F.functor.map (n.elim _ _)
  have v := vanishing_of_no_map h (F.functor.obj M) u
  obtain ⟨l,p⟩ := R.extend_by_lift g ((boundary_zero_iff s (R.push g)).mp (v.elim _ _))
  exact ⟨l,p,fun f k => subline_detects R m (k.trans p.symm)⟩

end
end EPI.ExtRow
