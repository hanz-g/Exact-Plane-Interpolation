import BiranIIPhysicalChosenResidueNonnegativePlaneFormalPair
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Actual same original principal formal trait: transport the already verified
central all-degree cohomology and corrected Euler formula to the literal
closed fibre on the SAME witnessed l. No proper-flat Euler constancy. -/
namespace BiranII.PhysicalChosenResidueFormalClosedEuler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.NativeChosenFormalPhysicalPair
open BiranII.NativeFormalChosenClosedCohomology
open BiranII.PhysicalChosenResiduePlaneSignedFullEuler
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PS →+* k)))
local notation "param" => (Spec.map (CommRingCat.ofHom
  (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PS) PowerSeries.X)))

def NativeFormalClosedEulerData
    {Z X Y : Scheme.{u}} (rZ : Z ⟶ Spec (CommRingCat.of k))
    (r0 : X ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ Spec (CommRingCat.of k))
    (Mcentral : Z.Modules) (M0 : X.Modules) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  (∀ q : ℕ, Module.Finite k (Cohomology M0 q)) ∧
    (∀ d : ℕ, Subsingleton (Cohomology M0 (d+2))) ∧
    (∀ q : ℕ, Module.finrank k (Cohomology M0 q) =
      Module.finrank k (Cohomology Mcentral q)) ∧
    ∀ N : ℕ,
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology M0 q) : ℤ)) =
        (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)) -
        (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ)

private theorem actual_native_closed_euler_data
    {Z X Y : Scheme.{u}} (rZ : Z ⟶ Spec (CommRingCat.of k))
    (r0 : X ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ Spec (CommRingCat.of k))
    (Mcentral : Z.Modules) (M0 : X.Modules) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ)
    (hC : ChosenPhysicalSignedPlaneFullEuler k rZ π Mcentral D₀ sH nH)
    (hIso : let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
      let _ : X.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
      ∀ q : ℕ, Nonempty (Cohomology Mcentral q ≃ₗ[k] Cohomology M0 q)) :
    NativeFormalClosedEulerData k rZ r0 π Mcentral M0 D₀ sH nH := by
  let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let e (q : ℕ) : Cohomology Mcentral q ≃ₗ[k] Cohomology M0 q := (hIso q).some
  have hDim (q : ℕ) : Module.finrank k (Cohomology M0 q) =
      Module.finrank k (Cohomology Mcentral q) := (e q).finrank_eq.symm
  refine ⟨?_,?_,hDim,?_⟩
  · intro q
    let _ : Module.Finite k (Cohomology Mcentral q) := hC.2.2.1 q
    exact Module.Finite.equiv (e q)
  · exact fun d => (e (d+2)).toEquiv.subsingleton_congr.mp (hC.1 d)
  · intro N
    calc
      _ = (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q *
          (Module.finrank k (Cohomology Mcentral q) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro q _hq
        rw [hDim q]
      _ = _ := hC.2.2.2.2 N

def NativeChosenCentralEulerInput
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (M : G.Modules)
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let fZ := cut.toFirstZero ≫ pullback.snd pE sZero
  let a := pullback.fst fZ (Spec.map α)
  let rZ := pullback.snd fZ (Spec.map α)
  let Mcentral := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback cut.toTotal).obj M)
  ChosenPhysicalSignedPlaneFullEuler k rZ π Mcentral D₀ sH nH

def NativeChosenFormalClosedEulerResult
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules)
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let fZ := cut.toFirstZero ≫ pullback.snd pE sZero
  let a := pullback.fst fZ (Spec.map α)
  let rZ := pullback.snd fZ (Spec.map α)
  let Mcentral := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback cut.toTotal).obj M)
  let jA := pullback.fst (b ≫ pE) l
  let pA := pullback.snd (b ≫ pE) l
  let MA := (Scheme.Modules.pullback jA).obj M
  let i0 := pullback.fst pA c
  let r0 := pullback.snd pA c
  let M0 := (Scheme.Modules.pullback i0).obj MA
  NativeFormalClosedEulerData k rZ r0 π Mcentral M0 D₀ sH nH

private theorem actual_chosen_formal_closed_euler_on_same_l
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules)
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ)
    (hC : NativeChosenCentralEulerInput k b pE K sZero cut α M π D₀ sH nH)
    (hP : NativeChosenFormalHigherPair k b pE K sZero cut α l M) :
    NativeChosenFormalClosedEulerResult k b pE K sZero cut α l M π D₀ sH nH := by
  let fZ := cut.toFirstZero ≫ pullback.snd pE sZero
  let a := pullback.fst fZ (Spec.map α)
  let rZ := pullback.snd fZ (Spec.map α)
  let Mcentral := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback cut.toTotal).obj M)
  let jA := pullback.fst (b ≫ pE) l
  let pA := pullback.snd (b ≫ pE) l
  let MA := (Scheme.Modules.pullback jA).obj M
  let i0 := pullback.fst pA c
  let r0 := pullback.snd pA c
  let M0 := (Scheme.Modules.pullback i0).obj MA
  have hc : NativeFormalChosenClosedCohomologyResult k (b ≫ pE) l a cut.toTotal rZ M := hP.1
  obtain ⟨_hFlat,_hProper,_e0,_hJ,_hR,_hM,hIso⟩ := hc
  exact actual_native_closed_euler_data k rZ r0 π Mcentral M0 D₀ sH nH hC hIso

def NativeChosenPrincipalFormalClosedEulerResult
    (R : CommRingCat.{u}) (δ : R) (μ : Spec R ⟶ Spec (CommRingCat.of (Polynomial k)))
    {G X : Scheme.{u}} (b : G ⟶ X)
    (pE : X ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (K : CommRingCat.{u}) (sZero : Spec K ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (cut : SecondPhysicalCut b (pullback.fst pE sZero)) (α : K ⟶ CommRingCat.of k)
    (M : G.Modules) {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let E : (Spec R).Opens := PrimeSpectrum.basicOpen δ
  ∃ l : Spec (CommRingCat.of PS) ⟶ E.toScheme,
    (l ≫ E.ι) ≫ μ = param ∧ c ≫ l = Spec.map α ≫ sZero ∧
    NativeChosenFormalHigherPair k b pE K sZero cut α l M ∧
    NativeChosenFormalClosedEulerResult k b pE K sZero cut α l M π D₀ sH nH

theorem actual_native_chosen_principal_formal_closed_euler
    (R : CommRingCat.{u}) (δ : R) (μ : Spec R ⟶ Spec (CommRingCat.of (Polynomial k)))
    {G X : Scheme.{u}} (b : G ⟶ X)
    (pE : X ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (K : CommRingCat.{u}) (sZero : Spec K ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (cut : SecondPhysicalCut b (pullback.fst pE sZero)) (α : K ⟶ CommRingCat.of k)
    (M : G.Modules) {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ)
    (hC : NativeChosenCentralEulerInput k b pE K sZero cut α M π D₀ sH nH)
    (hP : NativeChosenPrincipalFormalHigherPair k R δ μ b pE K sZero cut α M) :
    NativeChosenPrincipalFormalClosedEulerResult k R δ μ b pE K sZero cut α M π D₀ sH nH := by
  obtain ⟨l,hl,hResidue,hPair⟩ := hP
  exact ⟨l,hl,hResidue,hPair,
    actual_chosen_formal_closed_euler_on_same_l k b pE K sZero cut α l M π D₀ sH nH hC hPair⟩

end

open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

partial def withExactOriginalFormalPairTelescope
    (ty : Expr) (keep applied : Array Expr)
    (finish : Array Expr → Array Expr → Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  match ty.consumeMData with
  | .letE n dom val body nd =>
      withLetDecl n dom val (fun x => withExactOriginalFormalPairTelescope
        (body.instantiate1 x) (keep.push x) applied finish) (nondep := nd)
  | .forallE n dom body bi =>
      withLocalDecl n bi dom fun x => withExactOriginalFormalPairTelescope
        (body.instantiate1 x) (keep.push x) (applied.push x) finish
  | t =>
      unless t.isAppOfArity ``And 2 do throwError "Expected original exact central/formal pair conjunction"
      let a := t.getAppArgs
      finish keep applied a[0]! a[1]!

def originalFormalClosedEulerArgs (central pair : Expr) : MetaM (Array Expr) := do
  let t := central.getAppArgs
  let p := pair.getAppArgs
  unless t.size == 12 && p.size == 14 do
    throwError "Unexpected actual original central/principal pair operand count"
  return p ++ #[t[3]!,t[5]!,t[7]!,t[8]!,t[9]!,t[10]!,t[11]!]

set_option maxRecDepth 4096 in
run_cmd do
  let hn := ``BiranII.PhysicalChosenResidueNonnegativePlaneFormalPair.actual_original_physical_chosen_nonnegative_plane_formal_pair
  let h ← getConstInfo hn
  let (ty,p) ← liftTermElabM <| withExactOriginalFormalPairTelescope h.type #[] #[]
    fun keep args central pair => do
      unless central.isAppOfArity ``ChosenPhysicalSignedPlaneFullEuler 12 &&
          pair.isAppOfArity ``NativeChosenPrincipalFormalHigherPair 14 do
        throwError "Actual original central and principal pair predicates differ"
      let a ← originalFormalClosedEulerArgs central pair
      let hp := mkAppN (mkConst hn (h.levelParams.map Level.param)) args
      let hc := mkAppN (mkConst ``And.left) #[central,pair,hp]
      let hf := mkAppN (mkConst ``And.right) #[central,pair,hp]
      let n := ``NativeChosenPrincipalFormalClosedEulerResult
      let ci ← getConstInfo n
      let pTy := mkAppN (mkConst n (ci.levelParams.map Level.param)) a
      let f := ``actual_native_chosen_principal_formal_closed_euler
      let fi ← getConstInfo f
      let pf := mkAppN (mkConst f (fi.levelParams.map Level.param)) (a ++ #[hc,hf])
      return (← mkForallFVars keep (mkAppN (mkConst ``And) #[central,pTy]) (generalizeNondepLet := false),
        ← mkLambdaFVars keep (mkAppN (mkConst ``And.intro) #[central,pTy,hc,pf]) (generalizeNondepLet := false))
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
      !p.hasFVar && !p.hasLooseBVars && !p.hasMVar do
    throwError "Exact original formal closed Euler proposition and proof not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalChosenResidueFormalClosedEuler.actual_original_physical_chosen_formal_closed_euler
    levelParams := h.levelParams, type := ty, value := p })
end BiranII.PhysicalChosenResidueFormalClosedEuler
