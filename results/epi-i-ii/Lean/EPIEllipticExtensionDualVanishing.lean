import EPIEllipticExtensionDifferentials
import EPIEllipticExtensionNoFunctional
import TauCeti.AlgebraicGeometry.Modules.Differentials.SerreDuality.Quasicoherent

/-! In genus one, absence of a map to the structure sheaf forces vanishing of the full first cohomology. -/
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


theorem vanishing_dual (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V]
    (h : Subsingleton (Module.Dual k V)) : Subsingleton V :=
  (Module.subsingleton_dual_iff k).mp h

theorem vanishing_of_no_map (h : X.genus K = 1) (M : X.Modules) [M.IsQuasicoherent]
    (m : Subsingleton (M ⟶ unitLine X)) : Subsingleton (Cohomology M 1) := by
  obtain ⟨i⟩ := differential_iso h
  have zero : Subsingleton (M ⟶ X.relativeDifferentials K) :=
    ⟨fun a b => (cancel_mono i.hom).mp (m.elim _ _)⟩
  have u := InvertibleSheaf.high_degree_hypotheses_of_smooth (k:=K) (X:=X)
  let _ := u.choose
  let _ := u.choose_spec.1
  let _ := Scheme.IsCurveOver.of_smooth K X
  let _ := isInvertible_relativeDifferentials K (X:=X)
  exact vanishing_dual K (Cohomology M 1)
    (residueTraceDualityEquiv u.choose_spec.2.2.2 M).surjective.subsingleton

theorem h1_nonsplit (h : X.genus K = 1)
    (b : Module.finrank K (Cohomology (unitLine X) 0) = 1)
    (R : ExtRow (unitLine X) B) [R.E.IsQuasicoherent]
    (m : Subsingleton (B ⟶ unitLine X))
    (n : ¬ ∃ f : B ⟶ R.E, f ≫ R.p = 𝟙 B) :
    Subsingleton (Cohomology R.E 1) :=
  vanishing_of_no_map h R.E (no_functional R b m n)

end
end EPI.ExtRow
