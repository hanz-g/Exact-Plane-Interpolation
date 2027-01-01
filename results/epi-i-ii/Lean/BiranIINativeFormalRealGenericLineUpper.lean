import BiranIINativeFormalSelectedLineUpper
import BiranIINativeFormalGenericGroundSections
/-! Native proper flat formal specialization upper bound for the actual
generic scheme, not a vector space selected by isomorphism independently.
The same fraction field action and same native pulled line are used. -/
namespace BiranII.NativeFormalRealGenericLineUpper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFormalSelectedLineUpper BiranII.NativeFormalGenericGroundSections
open EPI.ActualOpenDualFrame EPI.ActualSpecGlobalScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "L" => (FractionRing A)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : A →+* k)))
local notation "g" => (Spec.map (CommRingCat.ofHom (algebraMap A L)))
local notation "bK" => (Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* A)))
theorem actual_native_formal_real_generic_line_upper
    {G E Z : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of A) ⟶ E)
    (s : Spec (CommRingCat.of k) ⟶ E) (hl : c ≫ l = s)
    (z : Z ⟶ G) (r : Z ⟶ Spec (CommRingCat.of k)) (hZ : IsPullback z r p s)
    [Flat p] [IsProper p] [Nonempty Z] (M : G.Modules) (hM : HasNativeCofinalFrames M) :
    let X := CategoryTheory.Limits.pullback p l
    let pA := pullback.snd p l
    let _ : X.Over (Spec (CommRingCat.of A)) := ⟨pA⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨pA ≫ bK⟩
    let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨r⟩
    let D := X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A))
    let T := CategoryTheory.Limits.pullback p (g ≫ l)
    let _ : T.Over (Spec (CommRingCat.of L)) := ⟨pullback.snd p (g ≫ l)⟩
    IsIntegral X → IsIntegral D.toScheme →
    FiniteDimensional k Γ((Scheme.Modules.pullback z).obj M,⊤) →
    FiniteDimensional L Γ((Scheme.Modules.pullback (pullback.fst p (g ≫ l))).obj M,⊤) ∧
      Module.finrank L Γ((Scheme.Modules.pullback (pullback.fst p (g ≫ l))).obj M,⊤) ≤
        Module.finrank k Γ((Scheme.Modules.pullback z).obj M,⊤) := by
  intro X pA overA overK overZ D T overT hX hD hZfinite
  let _ : X.Over (Spec (CommRingCat.of A)) := overA
  let _ : X.Over (Spec (CommRingCat.of k)) := overK
  let _ : Z.Over (Spec (CommRingCat.of k)) := overZ
  let _ : T.Over (Spec (CommRingCat.of L)) := overT
  obtain ⟨q,Hq,hFin,hLe⟩ := actual_native_formal_selected_line_upper k p l s hl z r hZ M hM hX hD hZfinite
  let N := (Scheme.Modules.pullback (pullback.fst p l)).obj M
  let _ : Module L Γ(N,D) := Module.compHom Γ(N,D) (D.topIso.hom.hom.comp (coefficient q))
  let _ : FiniteDimensional L Γ(N,D) := hFin
  obtain ⟨e⟩ := actual_native_formal_generic_ground_sections k p l D q Hq M
  exact ⟨Module.Finite.of_injective e.toLinearMap e.injective,
    (le_of_eq e.finrank_eq).trans hLe⟩
end
end BiranII.NativeFormalRealGenericLineUpper
