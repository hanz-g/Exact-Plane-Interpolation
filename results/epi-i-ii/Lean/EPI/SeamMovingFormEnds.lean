import EPI.SeamMovingFormReduction

/-! Special and geometric generic fibres at the level of ideal sheaves. -/
namespace EPI.Incidence.Coble.MovingForm
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Hypersurface
open EPIOneMarkedRees EPI.PolynomialJet Image
variable {K : Type u} [Field K] {R : Type u} [CommRing R]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
theorem specialization {A B : Type u} [CommRing A] [CommRing B] {d : ℕ}
    {F : MvPolynomial (Fin 3) A} {G : MvPolynomial (Fin 3) B}
    (σ : A →+* B) (t : F.IsHomogeneous d) (u : G.IsHomogeneous d)
    (g : MvPolynomial.map σ F = G) :
    (Hypersurface.ideal t).comap (BlowBase.planeMap σ) = Hypersurface.ideal u := by
  subst G
  exact under_base σ t

theorem special_fast (V : Cover Y s) :
    (fast V).comap (BlowBase.planeMap PowerSeries.constantCoeff) =
      Hypersurface.ideal (fast_residual_degree V) :=
  specialization _ _ _ (fast_residual V)

theorem special_slow (V : Cover Y s) :
    (slow V).comap (BlowBase.planeMap PowerSeries.constantCoeff) =
      Hypersurface.ideal V.sextic.degree :=
  specialization _ _ _ (slow_residual V)

theorem generic_fast_ideal (V : Cover Y s) :
    (fast V).comap (BlowBase.planeMap (genericMap K)) =
      Hypersurface.ideal (ValuedArc.form_degree 67 q) :=
  specialization _ _ _ (fast_generic V)

theorem generic_slow_ideal (V : Cover Y s) :
    (slow V).comap (BlowBase.planeMap (genericMap K)) =
      Hypersurface.ideal (ValuedArc.form_degree 6 s) :=
  specialization _ _ _ (slow_generic V)

end
end EPI.Incidence.Coble.MovingForm
