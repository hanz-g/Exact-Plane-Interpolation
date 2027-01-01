import BiranIIPhysicalChosenResiduePlaneSignedFullEuler
import BiranIINativeChosenFormalPhysicalPair
import BiranIIOriginalSecondFormalGenericPlaneHigherVanishing
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! The actual same original chosen α/vE nonnegative coordinate-plane
family: exact central Euler/higher statement, actual formal principal
branch through the same residue, actual closed and generic line
cohomology comparison, and actual generic higher zero. No proper-flat
Euler constancy or generic H0 bound is claimed here. -/
namespace BiranII.PhysicalChosenResidueNonnegativePlaneFormalPair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeChosenFormalPhysicalPair
open BiranII.PhysicalChosenResiduePlaneSignedFullEuler
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe v

private theorem nat_signed_range (n : ℕ) : -2 ≤ (n : ℤ) := by omega

private theorem retainEtaleGraph {T : Sort v} {P Q R S U : T → Prop}
    (h : ∃ x, P x ∧ Q x ∧ R x ∧ S x ∧ U x) :
    ∃ x, Q x ∧ S x := by
  obtain ⟨x,_,hQ,_,hS,_⟩ := h
  exact ⟨x,hQ,hS⟩

end

open Lean Lean.Meta Lean.Elab Command
open BiranII.PhysicalCornerLocalContinuationSchema
set_option autoImplicit false

private partial def dropNativeHeadLets (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ val body _ => dropNativeHeadLets (body.instantiate1 val)
  | t => t

private def originalEtaleGraphs (xs : Array Expr) : MetaM Expr := do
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

private def genericLook (xs : Array Expr) (l hl degree d : Expr) (n : Name) :
    MetaM Expr := do
  match n.eraseMacroScopes with
  | `R => inferType (← physicalLocalLookup xs `t)
  | `r => mkAppM ``CommRingCat.Hom.hom #[← physicalLocalLookup xs `r]
  | `l => pure l
  | `hl => pure hl
  | `s => physicalLocalLookup xs `sH
  | `weight => physicalLocalLookup xs `nH
  | `n => pure degree
  | `d => pure d
  | m => physicalLocalLookup xs m

private def actualOriginalIteratedHigher (xs : Array Expr) (l hl degree d : Expr)
    (hGraphs : Expr) : MetaM Expr := do
  let nm := ``BiranII.OriginalSecondFormalGenericPlaneHigherVanishing.actual_original_second_formal_generic_fin3_positive_higher_zero
  let ci ← getConstInfo nm
  let con := mkConst nm (ci.levelParams.map Level.param)
  let mut ty ← inferType con
  let mut args : Array Expr := #[]
  while ty.consumeMData.isForall do
    let .forallE n dom body bi := ty.consumeMData | throwError "Expected actual original generic forall"
    let arg ←
      if bi == .instImplicit then
        if dom.consumeMData.getAppFn.isConstOf ``AlgebraicGeometry.Etale then
          physicalLocalLookup xs `hEtBase
        else synthInstance dom
      else genericLook xs l hl degree d n
    args := args.push arg
    ty := body.instantiate1 arg
  return mkAppN con (args ++ #[← physicalLocalLookup xs `V',
    ← physicalLocalLookup xs `hOwn,← physicalLocalLookup xs `hForeign,hGraphs])

private def originalMu (xs : Array Expr) : MetaM Expr := do
  let ty := (← inferType (← physicalLocalLookup xs `hRead)).consumeMData
  unless ty.isAppOfArity ``Eq 3 do throwError "Expected original exact parameter readback equality"
  return ty.getAppArgs[2]!

def originalPrincipalPairArgs (xs t : Array Expr) : MetaM (Array Expr) := do
  let G ← physicalLocalLookup xs `G
  let obj := Expr.proj ``BiranII.OriginalSecondRelativeReesBlowup.GluedSecondRees 0 G
  let b := Expr.proj ``BiranII.OriginalSecondRelativeReesBlowup.GluedSecondRees 1 G
  return #[t[0]!,t[1]!,← physicalLocalLookup xs `R,← physicalLocalLookup xs `δ,
    ← originalMu xs,obj,← physicalLocalLookup xs `X',b,
    ← physicalLocalLookup xs `pE,← physicalLocalLookup xs `K,
    ← physicalLocalLookup xs `sZero,← physicalLocalLookup xs `L,
    ← physicalLocalLookup xs `α,← physicalLocalLookup xs `Ltrue]

private def physicalFormalProof (xs t : Array Expr) (degree : Expr) : MetaM Expr := do
  let hGraphs ← originalEtaleGraphs xs
  let pre ← originalPrincipalPairArgs xs t
  let args := pre ++ #[← physicalLocalLookup xs `β,← physicalLocalLookup xs `r,
    ← physicalLocalLookup xs `hEt,← physicalLocalLookup xs `hβr,← physicalLocalLookup xs `hδ,
    ← physicalLocalLookup xs `hRead,← physicalLocalLookup xs `hPoint,
    ← physicalLocalLookup xs `hGflat,← physicalLocalLookup xs `hGproper]
  let fn := ``actual_native_chosen_principal_formal_higher_pair
  let ci ← getConstInfo fn
  unless ci.levelParams == [`u] do throwError "Unexpected exact native principal branch universe"
  let partialProof := mkAppN (mkConst fn [Level.param `u]) args
  let mut ty := ci.type
  for x in args do
    let .forallE _ _ body _ := ty.consumeMData
      | throwError "Original exact principal branch input count differs"
    ty := body.instantiate1 x
  let .forallE _ dom _ _ := ty.consumeMData | throwError "Expected actual generic higher proof operand"
  let hGeneric ← forallTelescopeReducing dom fun us _ => do
    unless us.size == 3 do throwError "Expected actual l, original parameter, and higher-degree binders"
    let p ← actualOriginalIteratedHigher xs us[0]! us[1]! degree us[2]! hGraphs
    mkLambdaFVars us p
  return mkApp partialProof hGeneric

/-- Keep every original physical operand of the already independently
checked signed statement, replacing only the signed degree/range by
its literal nonnegative natural degree and actual range proof. -/
private partial def withNonnegativeTelescope
    (ty : Expr) (keep applied : Array Expr) (degree : Option Expr) (hasRange : Bool)
    (tailName : Name)
    (finish : Array Expr → Array Expr → Expr → Array Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  match ty.consumeMData with
  | .letE n dom val body nd =>
      withLetDecl n dom val (fun x => withNonnegativeTelescope
        (body.instantiate1 x) (keep.push x) applied degree hasRange tailName finish) (nondep := nd)
  | .forallE n dom body bi =>
      if n.eraseMacroScopes == `D && degree.isNone && dom.consumeMData.isConstOf ``Int then
        withLocalDeclD `planeDegree (mkConst ``Nat) fun D => do
          let a := mkApp (mkConst ``Int.ofNat) D
          withNonnegativeTelescope (body.instantiate1 a) (keep.push D) (applied.push a)
            (some D) false tailName finish
      else if n.eraseMacroScopes == `hD && !hasRange then
        let some D := degree | throwError "Missing exact original signed degree before range"
        let a := mkApp (mkConst ``nat_signed_range) D
        withNonnegativeTelescope (body.instantiate1 a) keep (applied.push a) degree true tailName finish
      else
        withLocalDecl n bi dom fun x =>
          withNonnegativeTelescope (body.instantiate1 x) (keep.push x)
            (applied.push x) degree hasRange tailName finish
  | t =>
      let some D := degree | throwError "Missing original signed degree"
      unless hasRange && t.isAppOfArity tailName 12 do
        throwError "Original full signed central Euler tail differs"
      finish keep applied t t.getAppArgs D

def withExactOriginalNonnegativeFormalTelescope (ty : Expr) (tailName : Name)
    (finish : Array Expr → Array Expr → Expr → Array Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) :=
  withNonnegativeTelescope ty #[] #[] none false tailName finish

set_option maxRecDepth 4096 in
run_cmd do
  let held := ``BiranII.PhysicalChosenResiduePlaneSignedFullEuler.actual_original_physical_chosen_residue_plane_signed_full_euler
  let c ← getConstInfo held
  let (ty,p) ← liftTermElabM <| withExactOriginalNonnegativeFormalTelescope c.type
    ``BiranII.PhysicalChosenResiduePlaneSignedFullEuler.ChosenPhysicalSignedPlaneFullEuler
    fun keep args t targs D => do
      let central := mkAppN (mkConst held (c.levelParams.map Level.param)) args
      let pairArgs ← originalPrincipalPairArgs keep targs
      let pairTy := mkAppN (mkConst ``NativeChosenPrincipalFormalHigherPair [Level.param `u]) pairArgs
      let pair ← physicalFormalProof keep targs D
      let result := mkAppN (mkConst ``And) #[t,pairTy]
      let proof := mkAppN (mkConst ``And.intro) #[t,pairTy,central,pair]
      return (← mkForallFVars keep result (generalizeNondepLet := false),
        ← mkLambdaFVars keep proof (generalizeNondepLet := false))
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
      !p.hasFVar && !p.hasLooseBVars && !p.hasMVar do
    throwError "Original actual same physical nonnegative formal family proposition/proof not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalChosenResidueNonnegativePlaneFormalPair.actual_original_physical_chosen_nonnegative_plane_formal_pair
    levelParams := c.levelParams, type := ty, value := p })

end BiranII.PhysicalChosenResidueNonnegativePlaneFormalPair
