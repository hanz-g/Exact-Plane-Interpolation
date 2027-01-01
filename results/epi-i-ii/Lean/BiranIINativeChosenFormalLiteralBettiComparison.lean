import BiranIIPhysicalChosenResidueFormalFibreEulerSemicontinuity
import BiranIINativeFormalTraitLiteralSpecialization

/-! Restrict the actual all-prime specialization of the very same chosen
formal line to the literal PowerSeries constant coefficient and fraction
fibres. Separate this dependent residue-field reduction from original
physical cut geometry, which is consumed in the next actual theorem. -/
namespace BiranII.NativeChosenFormalLiteralBettiComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.PhysicalChosenResidueFormalTotalAllFinite
open BiranII.PhysicalChosenResidueFormalFibreEulerSemicontinuity
open BiranII.NativeFormalTraitLiteralSpecialization
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)
local notation "Kη" => (FractionRing PS)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PS →+* k)))
local notation "iη" => (Spec.map (CommRingCat.ofHom (algebraMap PS Kη)))

def NativeChosenFormalLiteralBettiResult
    {G E : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules) : Prop :=
  let X := Limits.pullback p l
  let jA : X ⟶ G := Limits.pullback.fst p l
  let rA : X ⟶ Spec (CommRingCat.of PS) := Limits.pullback.snd p l
  let MA : X.Modules := (Scheme.Modules.pullback jA).obj M
  let Xclosed := Limits.pullback rA c
  let Xeta := Limits.pullback rA iη
  let M0 := (Scheme.Modules.pullback (Limits.pullback.fst rA c)).obj MA
  let Mη := (Scheme.Modules.pullback (Limits.pullback.fst rA iη)).obj MA
  let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨Limits.pullback.snd rA c⟩
  let _ : Xeta.Over (Spec (CommRingCat.of Kη)) := ⟨Limits.pullback.snd rA iη⟩
  ∀ n : ℕ, Module.finrank Kη (Cohomology Mη n) ≤ Module.finrank k (Cohomology M0 n)

set_option linter.dupNamespace false in
/-- Keep the original name for the same line and the same two fibres. -/
abbrev NativeChosenFormalLiteralBettiComparison {G E : Scheme.{u}} (p : G ⟶ E)
    (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules) :=
  NativeChosenFormalLiteralBettiResult k p l M

theorem actual_native_chosen_formal_literal_betti_comparison
    {G E : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules) (hAll : NativeChosenFormalTotalAllFinite k p l M) :
    NativeChosenFormalLiteralBettiResult k p l M :=
  actual_native_formal_trait_literal_betti_of_residue_specialization k
    (Limits.pullback.snd p l) ((Scheme.Modules.pullback (Limits.pullback.fst p l)).obj M)
    hAll.2.1 hAll.2.2.2.1 (actual_native_chosen_formal_fibre_invariants k p l M hAll).2.2.1

end
end BiranII.NativeChosenFormalLiteralBettiComparison
