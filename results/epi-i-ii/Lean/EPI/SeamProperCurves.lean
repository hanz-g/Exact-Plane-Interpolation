import EPI.SeamProperSmooth

/-! Both normal zero schemes are smooth curves. The algebras have their specified ranks on every nonempty base chart. -/
namespace EPI.Incidence.Coble.ProperBridge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
open EPI.Incidence.Coble.Copies
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.Normal
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
variable (r : Resolution V) (Q : NormalBase.Quartics (point e))
open EPI.Incidence.Coble.GlobalBridge
variable [CharZero K] [IsAlgClosed K] (s : Side)
omit [CharZero K] [IsAlgClosed K] in
theorem smooth_center : SmoothOfRelativeDimension 1 (ground r Q) := by
  unfold ground
  have := smooth_line K
  exact inferInstanceAs (SmoothOfRelativeDimension (0+1)
    ((normalization r Q).hom ≫ LineScheme.base K))

theorem smooth_normal : SmoothOfRelativeDimension 1 (down r Q s ≫ ground r Q) := by
  have := smooth_center r Q
  have := etale_down r Q s
  exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (down r Q s ≫ ground r Q))

theorem split_free {Z : Scheme.{u}} {n : ℕ} (p : Copies.Patch n Z) :
    Module.Free p.A p.B ∧ Module.Finite p.A p.B :=
  ⟨Module.Free.of_equiv p.splitAlg.symm.toLinearEquiv,
    Module.Finite.of_surjective p.splitAlg.symm.toLinearMap p.splitAlg.symm.surjective⟩

theorem split_rank {Z : Scheme.{u}} {n : ℕ} (p : Copies.Patch n Z) [Nontrivial p.A] :
    Module.finrank p.A p.B = n :=
  p.splitAlg.toLinearEquiv.finrank_eq.trans (by simp)

include r in
theorem finite_free (j : GlobalBridge.Index V) :
    Module.Free (GroundRing Q j) (EquationRing Q s j) ∧
    Module.Finite (GroundRing Q j) (EquationRing Q s j) :=
  split_free (GlobalBridge.above r Q s j)

include r in
theorem rank (j : GlobalBridge.Index V) [Nontrivial (GroundRing Q j)] :
    Module.finrank (GroundRing Q j) (EquationRing Q s j) = number s := by
  let p := GlobalBridge.above r Q s j
  have : Nontrivial p.A := inferInstanceAs (Nontrivial (GroundRing Q j))
  exact split_rank p

end
end EPI.Incidence.Coble.ProperBridge
