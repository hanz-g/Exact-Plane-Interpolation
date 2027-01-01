import BiranIIChosenBaseChangeRank
import BiranIIProjectiveTraitBetti
import BiranIINativeChosenFormalPhysicalBettiComparison

/-! Same chosen residue, physical cut and iterated generic fibre.
No higher vanishing or precomputed cohomology equivalences are required. -/
namespace BiranII.ExplicitProjectivity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSecondRelativeReesPhysicalCut EPI.ActualOpenDualFrame
open BiranII.NativeFormalSelectedPhysicalCutUpper BiranII.NativeChosenFormalPhysicalBettiComparison
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)

local notation "Kη" => (FractionRing PS)
local notation "c₀" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PS →+* k)))
local notation "iη" => (Spec.map (CommRingCat.ofHom (algebraMap PS Kη)))

theorem projective_physical_betti
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules)
    (hl : c₀ ≫ l = Spec.map α ≫ sZero)
    (hf : Flat (pullback.snd (b ≫ pE) l))
    (h : Projective (pullback.snd (b ≫ pE) l))
    (fr : HasNativeCofinalFrames ((Scheme.Modules.pullback (pullback.fst (b ≫ pE) l)).obj M)) :
    NativeChosenPhysicalBettiComparison k b pE K sZero cut α l M := by
  let p := b ≫ pE
  let fZ := cut.toFirstZero ≫ pullback.snd pE sZero
  let a := pullback.fst fZ (Spec.map α)
  let rZ := pullback.snd fZ (Spec.map α)
  have hZ : IsPullback (a ≫ cut.toTotal) rZ p (c₀ ≫ l) := by
    rw [hl]
    exact actual_native_selected_physical_cut_cartesian k b pE K sZero cut α
  have z := chosen_fiber_rank k p l c₀ _ _ hZ M _
    ((Scheme.Modules.pullbackComp a cut.toTotal).app M)
  let fη := pullback.fst pE (iη ≫ l)
  have hF : IsPullback (pullback.fst b fη) (pullback.snd b fη ≫ pullback.snd pE (iη ≫ l))
      p (iη ≫ l) :=
    (IsPullback.of_hasPullback b fη).paste_vert (IsPullback.of_hasPullback pE (iη ≫ l))
  have g := chosen_fiber_rank Kη p l iη _ _ hF M _ (Iso.refl _)
  have u := projective_trait_betti k p l M h hf fr
  intro n
  exact (g n).symm.trans_le ((u n).trans_eq (z n))

end
end BiranII.ExplicitProjectivity
