import BiranIIPhysicalChosenResidueFormalTotalLowDegree
import BiranIIOriginalSecondFormalNonnegativePlaneCompositeHigherFinite
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Exact original chosen physical plane, same α and witnessed principal
formal l from the actual low-degree composite theorem. Retain the
whole original central, closed and fraction packet and its exact
parameter/residue equations, and merge the actual same-l total H0/H1
finiteness with the actual nonnegative plane higher finite and zero
comparison. No second choice of l, no general proper coherent
finiteness hypothesis. -/
namespace BiranII.PhysicalChosenResidueFormalTotalAllFinite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.NativeChosenFormalPhysicalPair
open BiranII.PhysicalChosenResidueFormalClosedEuler
open BiranII.PhysicalChosenResidueFormalTotalLowDegree
open BiranII.OriginalSecondFormalNonnegativePlaneCompositeHigherFinite
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PS →+* k)))
local notation "param" => (Spec.map (CommRingCat.ofHom
  (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PS) PowerSeries.X)))

def NativeChosenFormalTotalAllFinite
    {G E : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules) : Prop :=
  let X := pullback p l
  let jA := pullback.fst p l
  let rA := pullback.snd p l
  let MA := (Scheme.Modules.pullback jA).obj M
  let _ : X.Over (Spec (CommRingCat.of PS)) := ⟨rA⟩
  Flat rA ∧ IsProper rA ∧ IsIntegral X ∧ HasNativeCofinalFrames MA ∧
    (∀ degree : ℕ, Module.Finite PS (Cohomology MA degree)) ∧
    (∀ degree : ℕ, Subsingleton (Cohomology MA (degree+2)))

def NativeChosenPrincipalFormalClosedAllFiniteResult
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
    NativeChosenFormalClosedEulerResult k b pE K sZero cut α l M π D₀ sH nH ∧
    NativeChosenFormalTotalAllFinite k (b ≫ pE) l M

theorem actual_native_chosen_principal_formal_closed_all_finite
    (R : CommRingCat.{u}) (δ : R) (μ : Spec R ⟶ Spec (CommRingCat.of (Polynomial k)))
    {G X : Scheme.{u}} (b : G ⟶ X)
    (pE : X ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (K : CommRingCat.{u}) (sZero : Spec K ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (cut : SecondPhysicalCut b (pullback.fst pE sZero)) (α : K ⟶ CommRingCat.of k)
    (M : G.Modules) {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ)
    (hLow : NativeChosenPrincipalFormalClosedLowDegreeResult k R δ μ b pE K sZero cut α M π D₀ sH nH)
    (hHigher : ∀ l : Spec (CommRingCat.of PS) ⟶ (Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ)),
      (l ≫ (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen δ))) ≫ μ = param →
      FormalCompositeHigherFiniteZeroInputs k (pullback.snd (b ≫ pE) l)
        ((Scheme.Modules.pullback (pullback.fst (b ≫ pE) l)).obj M)) :
    NativeChosenPrincipalFormalClosedAllFiniteResult k R δ μ b pE K sZero cut α M π D₀ sH nH := by
  obtain ⟨l,hl,hResidue,hPair,hC,hL⟩ := hLow
  obtain ⟨hFlat,hProper,hInt,hM,hZero,hOne⟩ := hL
  have hH := hHigher l hl
  refine ⟨l,hl,hResidue,hPair,hC,hFlat,hProper,hInt,hM,?_,?_⟩
  · intro degree
    cases degree with
    | zero => exact hZero
    | succ degree =>
      cases degree with
      | zero => exact hOne
      | succ degree => exact (hH degree).1
  · intro degree
    exact (hH degree).2

end

open Lean Lean.Meta Lean.Elab Command
open BiranII.PhysicalCornerLocalContinuationSchema
set_option autoImplicit false
universe v
private theorem retainEtaleGraph {T : Sort v} {P Q R S U : T → Prop}
    (h : ∃ x, P x ∧ Q x ∧ R x ∧ S x ∧ U x) :
    ∃ x, Q x ∧ S x := by
  obtain ⟨x,_,hQ,_,hS,_⟩ := h
  exact ⟨x,hQ,hS⟩

private partial def dropNativeHeadLets (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ val body _ => dropNativeHeadLets (body.instantiate1 val)
  | t => t

private def originalAllFiniteEtaleGraphs (xs : Array Expr) : MetaM Expr := do
  let hEach ← physicalLocalLookup xs `hEach
  let .forallE n ty body bi := (← inferType hEach).consumeMData
    | throwError "Expected original own-label graph input"
  withLocalDecl n bi ty fun a => do
    let h := mkApp hEach a
    let t := dropNativeHeadLets (body.instantiate1 a)
    unless t.isAppOfArity ``And 2 do throwError "Expected original full own-mark row"
    let tq := t.getAppArgs
    let witness := mkAppN (mkConst ``And.left) #[tq[0]!,tq[1]!,h]
    let e := dropNativeHeadLets tq[0]!
    unless e.isAppOfArity ``Exists 2 do throwError "Expected original own-label graph witness"
    let es := e.getAppArgs
    let .lam m dom body mbi := es[1]!.consumeMData
      | throwError "Expected original actual graph witness predicate"
    let mut rest := body.consumeMData
    let mut ps : Array Expr := #[]
    for _i in [0:4] do
      unless rest.isAppOfArity ``And 2 do
        throwError "Expected actual graph pullback/ideal/coeff/etale/flat fields"
      let ab := rest.getAppArgs
      ps := ps.push (.lam m dom ab[0]! mbi)
      rest := ab[1]!.consumeMData
    let out := mkAppN (mkConst ``retainEtaleGraph e.getAppFn.constLevels!)
      (#[es[0]!] ++ ps ++ #[.lam m dom rest mbi,witness])
    mkLambdaFVars #[a] out

private def originalAllFiniteCompositeLook (xs : Array Expr) (l hl : Expr) (n : Name) : MetaM Expr := do
  match n.eraseMacroScopes with
  | `R => inferType (← physicalLocalLookup xs `t)
  | `r => mkAppM ``CommRingCat.Hom.hom #[← physicalLocalLookup xs `r]
  | `l => pure l
  | `hl => pure hl
  | `s => physicalLocalLookup xs `sH
  | `weight => physicalLocalLookup xs `nH
  | `d => physicalLocalLookup xs `planeDegree
  | `hEt => physicalLocalLookup xs `hCoord
  | m => physicalLocalLookup xs m

private def actualOriginalCompositeHigherFinite (xs : Array Expr) (l hl hGraphs : Expr) : MetaM Expr := do
  let nm := ``BiranII.OriginalSecondFormalNonnegativePlaneCompositeHigherFinite.actual_original_second_formal_nonnegative_plane_composite_higher_finite
  let ci ← getConstInfo nm
  let con := mkConst nm (ci.levelParams.map Level.param)
  let mut ty ← inferType con
  let mut args : Array Expr := #[]
  while ty.consumeMData.isForall do
    let .forallE n dom body bi := ty.consumeMData | throwError "Expected actual original composite forall"
    let arg ←
      if bi == .instImplicit then
        if dom.consumeMData.getAppFn.isConstOf ``AlgebraicGeometry.Etale then
          physicalLocalLookup xs `hEtBase
        else synthInstance dom
      else originalAllFiniteCompositeLook xs l hl n
    args := args.push arg
    ty := body.instantiate1 arg
  unless args.size == 41 do throwError s!"Unexpected exact original higher finite header count {args.size}"
  return mkAppN con (args ++ #[← physicalLocalLookup xs `V',
    ← physicalLocalLookup xs `hOwn,← physicalLocalLookup xs `hForeign,hGraphs])

set_option maxRecDepth 4096 in
run_cmd do
  let hn := ``BiranII.PhysicalChosenResidueFormalTotalLowDegree.actual_original_physical_chosen_formal_total_low_degree
  let h ← getConstInfo hn
  let (ty,p) ← liftTermElabM <| withExactOriginalFormalPairTelescope h.type #[] #[]
    fun keep args central closed => do
      unless central.isAppOfArity ``BiranII.PhysicalChosenResiduePlaneSignedFullEuler.ChosenPhysicalSignedPlaneFullEuler 12 &&
          closed.isAppOfArity ``BiranII.PhysicalChosenResidueFormalTotalLowDegree.NativeChosenPrincipalFormalClosedLowDegreeResult 21 do
        throwError "Exact old physical low-degree predicates differ"
      let hGraphs ← originalAllFiniteEtaleGraphs keep
      let nativeArgs := closed.getAppArgs
      let hp := mkAppN (mkConst hn (h.levelParams.map Level.param)) args
      let hc := mkAppN (mkConst ``And.left) #[central,closed,hp]
      let hf := mkAppN (mkConst ``And.right) #[central,closed,hp]
      let fn := ``actual_native_chosen_principal_formal_closed_all_finite
      let fi ← getConstInfo fn
      let mainArgs := nativeArgs.push hf
      let mut fTy := fi.type
      for x in mainArgs do
        let .forallE _ _ body _ := fTy.consumeMData
          | throwError "Exact chosen all-degree finite input count differs"
        fTy := body.instantiate1 x
      let .forallE _ domain _ _ := fTy.consumeMData | throwError "Expected actual same-l composite input"
      let hHigher ← do
        let .forallE lName lDom lBody lBi := domain.consumeMData
          | throwError "Expected literal exact formal l binder"
        withLocalDecl lName lBi lDom fun l => do
          let .forallE hlName hlDom hlBody hlBi := (lBody.instantiate1 l).consumeMData
            | throwError "Expected literal exact formal parameter equality binder"
          withLocalDecl hlName hlBi hlDom fun hl => do
            let tail := (hlBody.instantiate1 hl).consumeMData
            unless tail.isAppOfArity
                ``BiranII.OriginalSecondFormalNonnegativePlaneCompositeHigherFinite.FormalCompositeHigherFiniteZeroInputs 5 do
              throwError "Expected exact original composite higher finite tail without unfolding degree"
            let pr ← actualOriginalCompositeHigherFinite keep l hl hGraphs
            mkLambdaFVars #[l,hl] pr
      let n := ``NativeChosenPrincipalFormalClosedAllFiniteResult
      let ci ← getConstInfo n
      let pTy := mkAppN (mkConst n (ci.levelParams.map Level.param)) nativeArgs
      let pf := mkAppN (mkConst fn (fi.levelParams.map Level.param)) (mainArgs.push hHigher)
      return (← mkForallFVars keep (mkAppN (mkConst ``And) #[central,pTy]) (generalizeNondepLet := false),
        ← mkLambdaFVars keep (mkAppN (mkConst ``And.intro) #[central,pTy,hc,pf]) (generalizeNondepLet := false))
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
      !p.hasFVar && !p.hasLooseBVars && !p.hasMVar do
    throwError "Exact original same chosen formal all-degree finite proposition and proof not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalChosenResidueFormalTotalAllFinite.actual_original_physical_chosen_formal_total_all_finite
    levelParams := h.levelParams, type := ty, value := p })
end BiranII.PhysicalChosenResidueFormalTotalAllFinite
