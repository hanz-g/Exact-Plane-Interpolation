import BiranIINativeFormalLineGenericRank
import BiranIINativeFormalSameClosedGroundSections
import BiranIINativeFormalClosedPointAwayGeneric
import BiranIINativeFormalClosedFibreAffine
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.PowerSeries.Inverse
/-! The genuine rank inequality for the native line of the same proper
flat formal branch and its original selected closed Z. No independent
closed vector space or comparison field is chosen. Integral total and
generic open are supplied by the actual original Rees geometry. -/
namespace BiranII.NativeFormalSelectedLineUpper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open BiranII.FormalBaseChangeSameSelectedFibre BiranII.NativeFormalSameClosedGroundSections
open BiranII.NativeFormalLineGenericRank BiranII.NativeFormalClosedFibreAffine
open BiranII.NativeFormalClosedPointAwayGeneric
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSpecGlobalScalar
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "L" => (FractionRing A)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : A →+* k)))
local notation "bK" => (Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* A)))
theorem actual_native_formal_selected_line_upper
    {G E Z : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of A) ⟶ E)
    (s : Spec (CommRingCat.of k) ⟶ E) (hl : c ≫ l = s)
    (z : Z ⟶ G) (r : Z ⟶ Spec (CommRingCat.of k)) (hZ : IsPullback z r p s)
    [Flat p] [IsProper p] [Nonempty Z] (M : G.Modules) (hM : HasNativeCofinalFrames M) :
    let X := pullback p l
    let j := pullback.fst p l
    let pA := pullback.snd p l
    let _ : X.Over (Spec (CommRingCat.of A)) := ⟨pA⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨pA ≫ bK⟩
    let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨r⟩
    let N := (Scheme.Modules.pullback j).obj M
    let D := X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A))
    IsIntegral X → IsIntegral D.toScheme →
    FiniteDimensional k Γ((Scheme.Modules.pullback z).obj M,⊤) →
    ∃ q : D.toScheme ⟶ Spec (CommRingCat.of L),
      IsPullback q D.ι (Spec.map (CommRingCat.ofHom (algebraMap A L))) pA ∧
      letI : Module L Γ(N,D) := Module.compHom Γ(N,D) (D.topIso.hom.hom.comp (coefficient q))
      FiniteDimensional L Γ(N,D) ∧
      Module.finrank L Γ(N,D) ≤ Module.finrank k Γ((Scheme.Modules.pullback z).obj M,⊤) := by
  intro X j pA overA overK overZ N D hX hD hZfinite
  let _ : X.Over (Spec (CommRingCat.of A)) := overA
  let _ : X.Over (Spec (CommRingCat.of k)) := overK
  let _ : Z.Over (Spec (CommRingCat.of k)) := overZ
  let _ : IsIntegral X := hX
  let _ : IsIntegral D.toScheme := hD
  let _ : FiniteDimensional k Γ((Scheme.Modules.pullback z).obj M,⊤) := hZfinite
  let _ : Flat pA := inferInstanceAs (Flat (pullback.snd p l))
  let _ : Flat (X ↘ Spec (CommRingCat.of A)) := by
    change Flat pA
    exact inferInstanceAs (Flat (pullback.snd p l))
  let _ : IsProper pA := inferInstanceAs (IsProper (pullback.snd p l))
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian pA
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace pA
  let i := pullback.fst pA c
  let b := pullback.snd pA c
  let I := i.ker
  let _ : I.subscheme.Over (Spec (CommRingCat.of k)) := ⟨I.subschemeι ≫ pA ≫ bK⟩
  let _ : I.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  obtain ⟨eZ⟩ := actual_native_formal_same_closed_ground_sections k p l s hl z r hZ M
  let _ : FiniteDimensional k Γ((Scheme.Modules.pullback I.subschemeι).obj N,⊤) :=
    Module.Finite.of_injective eZ.toLinearMap eZ.injective
  have hI (U : X.affineOpens) : I.ideal U = Ideal.span
      {(X.presheaf.map U.val.leTop.op (baseRingToGlobalSections A X (PowerSeries.X : A)))} :=
    actual_native_DVR_closed_fibre_ideal k U
  have hReg (U : X.affineOpens) : Function.Injective (fun a : Γ(X,U.val) =>
      (X.presheaf.map U.val.leTop.op (baseRingToGlobalSections A X (PowerSeries.X : A))) * a) :=
    actual_native_DVR_flat_parameter_regular k U
  obtain ⟨_,_,e,_,_,_⟩ := actual_formal_basechange_same_selected_closed_fibre k p l s hl z r hZ M
  let y := e.hom (Classical.choice (inferInstance : Nonempty Z))
  let x := i y
  have hx : x ∉ D := actual_native_formal_closed_point_away_generic (X := X) k y
  have hNe : (D : Set X).Nonempty := by
    let w : ↥D := Classical.choice (inferInstance : Nonempty D.toScheme)
    exact ⟨w.val,w.property⟩
  have hN : HasNativeCofinalFrames N := pullback_hasNativeCofinalFrames j M hM
  obtain ⟨q,Hq,hFin,hLe⟩ := actual_native_formal_line_generic_finrank_le_closed
    k rfl I N hN hI hReg x hx hNe inferInstance
  exact ⟨q,Hq,hFin,hLe.trans (le_of_eq eZ.finrank_eq)⟩

end
end BiranII.NativeFormalSelectedLineUpper
