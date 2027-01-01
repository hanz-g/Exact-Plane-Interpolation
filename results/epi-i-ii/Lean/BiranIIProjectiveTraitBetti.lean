import BiranIIProjectiveFlatSpecialization
import BiranIINativeChosenFormalLiteralBettiComparison

/-! The actual formal trait. The comparison uses no higher vanishing
or integrality of the total space. -/
namespace BiranII.ExplicitProjectivity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeChosenFormalLiteralBettiComparison
open BiranII.NativeFormalTraitLiteralSpecialization EPI.ActualOpenDualFrame
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)

theorem projective_trait_betti {G E : Scheme.{u}} (p : G ⟶ E)
    (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules)
    (h : Projective (pullback.snd p l)) (hf : Flat (pullback.snd p l))
    (fr : HasNativeCofinalFrames ((Scheme.Modules.pullback (pullback.fst p l)).obj M)) :
    NativeChosenFormalLiteralBettiResult k p l M := by
  let r := pullback.snd p l
  let _ : (pullback p l).Over (Spec (.of PS)) := ⟨r⟩
  have _ : (pullback p l).IsProjectiveOver PS := h
  have a : IsProper r := inferInstanceAs (IsProper (pullback p l ↘ Spec (.of PS)))
  obtain ⟨_,c⟩ := h.comparison _ fr
  apply actual_native_formal_trait_literal_betti_of_residue_specialization k r _ a fr
  intro n x y t
  exact (c ((PrimeSpectrum.le_iff_specializes x y).mpr t)).1 n

end
end BiranII.ExplicitProjectivity
