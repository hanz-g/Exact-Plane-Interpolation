import EPILinearConormalFamily
import EPI.NormalDual

/-! Coordinates determined by a single implication on lifts. An
initial dimension comparison can be arbitrary. The final comparison
is uniquely determined by the whole family of conormal classes. -/
namespace EPI.ActualNormalConnecting.Realized
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening BiranII.NativeClosedLineDiagram
open LineExtension
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w y
variable {k : Type u} [Field k] {X Z : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k))]
  {V : Type v} [AddCommGroup V] [Module k V] {ι : Type w}
  {i : Z ⟶ X} {s : ι → Γ(X,⊤)} (t : ι → V →ₗ[k] k)
  (gen : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range s)))
  (d : V → Direction i) (eval : ∀ v, (d v).Evaluates s t v)
  {L : Z.Modules} (P : LiftedLine d L) (C : Realized k L)


variable [IsClosedImmersion i] [∀ v, IsClosedImmersion (d v).j]
  {W : Type y} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

include gen eval in
theorem unique_coordinates (b : V →ₗ[k] W) (onto : Function.Surjective b)
    (lifts : ∀ v, extendsIn d P C v → b v = 0) :
    let _ := overClosed k C.ideal
    Nonempty (C.group ≃ₗ[k] W) →
    ∃! g : C.group ≃ₗ[k] W, ∀ v, g (familyClass d P C v) = b v := by
  let _ := overClosed k C.ideal
  dsimp only
  rintro ⟨e⟩
  let _ : FiniteDimensional k C.group := Module.Finite.equiv e.symm
  obtain ⟨l,hl⟩ := family_linear t gen d eval P C
  have h : ∀ v, l v = 0 → b v = 0 := fun v hv =>
    lifts v ((family_zero d P C v).mp ((hl v).symm.trans hv))
  obtain ⟨g,hg⟩ := EPI.Incidence.Coble.Normal.perfect h onto e.finrank_eq
  have u (v : V) : g (familyClass d P C v) = b v :=
    (congrArg g (hl v).symm).trans (hg v)
  refine ⟨g,u,fun e' he' => ?_⟩
  ext z
  obtain ⟨v,hv⟩ := onto (g z)
  have w : familyClass d P C v = z := g.injective ((u v).trans hv)
  exact (congrArg e' w.symm).trans ((he' v).trans hv)

end
end EPI.ActualNormalConnecting.Realized
