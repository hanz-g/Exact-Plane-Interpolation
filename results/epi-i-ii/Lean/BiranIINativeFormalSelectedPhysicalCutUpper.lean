import BiranIINativeFormalRealGenericLineUpper
/-! The actual selected scalar fibre of the actual physical Rees cut is
the Cartesian fibre of the whole original family. The native line on that
same selected cut is literally the composite pullback, giving the exact
formal-specialization bound for those same objects. -/
namespace BiranII.NativeFormalSelectedPhysicalCutUpper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondRelativeReesPhysicalCut BiranII.NativeFormalRealGenericLineUpper
open BiranII.NativeIsoGroundGlobalSections EPI.ActualOpenDualFrame EPI.ActualSpecGlobalScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "Q" => (FractionRing A)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : A →+* k)))
local notation "g" => (Spec.map (CommRingCat.ofHom (algebraMap A Q)))
local notation "bK" => (Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* A)))
theorem actual_native_selected_physical_cut_cartesian
    {G E X : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (L : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) :
    let fZ := L.toFirstZero ≫ pullback.snd pE sZero
    let z := pullback.fst fZ (Spec.map α) ≫ L.toTotal
    let rZ := pullback.snd fZ (Spec.map α)
    IsPullback z rZ (b ≫ pE) (Spec.map α ≫ sZero) := by
  intro fZ z rZ
  have Hcut : IsPullback L.toTotal fZ (b ≫ pE) sZero :=
    L.cartesian.paste_vert (IsPullback.of_hasPullback pE sZero)
  exact ((IsPullback.of_hasPullback fZ (Spec.map α)).flip.paste_vert Hcut.flip).flip

theorem actual_native_formal_selected_physical_cut_upper
    {G E X : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (L : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k)
    (l : Spec (CommRingCat.of A) ⟶ E) (hl : c ≫ l = Spec.map α ≫ sZero)
    [Flat (b ≫ pE)] [IsProper (b ≫ pE)]
    (M : G.Modules) (hM : HasNativeCofinalFrames M) :
    let fZ := L.toFirstZero ≫ pullback.snd pE sZero
    let Z := CategoryTheory.Limits.pullback fZ (Spec.map α)
    let a := pullback.fst fZ (Spec.map α)
    let rZ := pullback.snd fZ (Spec.map α)
    let N := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback L.toTotal).obj M)
    let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
    let T := CategoryTheory.Limits.pullback (b ≫ pE) l
    let pA := pullback.snd (b ≫ pE) l
    let _ : T.Over (Spec (CommRingCat.of A)) := ⟨pA⟩
    let _ : T.Over (Spec (CommRingCat.of k)) := ⟨pA ≫ bK⟩
    let U := T.basicOpen (baseRingToGlobalSections A T (PowerSeries.X : A))
    let Gη := CategoryTheory.Limits.pullback (b ≫ pE) (g ≫ l)
    let _ : Gη.Over (Spec (CommRingCat.of Q)) := ⟨pullback.snd (b ≫ pE) (g ≫ l)⟩
    Nonempty Z → IsIntegral T → IsIntegral U.toScheme → FiniteDimensional k Γ(N,⊤) →
      FiniteDimensional Q Γ((Scheme.Modules.pullback (pullback.fst (b ≫ pE) (g ≫ l))).obj M,⊤) ∧
      Module.finrank Q Γ((Scheme.Modules.pullback (pullback.fst (b ≫ pE) (g ≫ l))).obj M,⊤) ≤
        Module.finrank k Γ(N,⊤) := by
  intro fZ Z a rZ N overZ T pA overA overK U Gη overG hZne hT hU hFin
  let _ : Z.Over (Spec (CommRingCat.of k)) := overZ
  let _ : T.Over (Spec (CommRingCat.of A)) := overA
  let _ : T.Over (Spec (CommRingCat.of k)) := overK
  let _ : Gη.Over (Spec (CommRingCat.of Q)) := overG
  let _ : Nonempty Z := hZne
  let _ : FiniteDimensional k Γ(N,⊤) := hFin
  let z : Z ⟶ G := a ≫ L.toTotal
  have hZ : IsPullback z rZ (b ≫ pE) (Spec.map α ≫ sZero) :=
    actual_native_selected_physical_cut_cartesian k b pE K sZero L α
  let eM := (pullbackComp a L.toTotal).app M
  let e : Γ(N,⊤) ≃ₗ[k] Γ((Scheme.Modules.pullback z).obj M,⊤) :=
    nativeActualModuleIsoGroundSections k eM
  have hFin' : FiniteDimensional k Γ((Scheme.Modules.pullback z).obj M,⊤) :=
    Module.Finite.of_injective e.symm.toLinearMap e.symm.injective
  obtain ⟨hF,hLe⟩ := actual_native_formal_real_generic_line_upper k
    (b ≫ pE) l (Spec.map α ≫ sZero) hl z rZ hZ M hM hT hU hFin'
  exact ⟨hF,hLe.trans (le_of_eq e.finrank_eq.symm)⟩
end
end BiranII.NativeFormalSelectedPhysicalCutUpper
