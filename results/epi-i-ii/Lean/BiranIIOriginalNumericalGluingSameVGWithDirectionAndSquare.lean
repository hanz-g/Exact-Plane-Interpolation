import BiranIIOriginalNumericalGluingSameVGActualSquare
import BiranIIOriginalNumericalGluingVeryGeneralWithDirection
import Lean.Elab.Command
import Lean.Util.FindExpr
import Lean.Util.ShareCommon

/-! Extend the actual already checked original outer result, without opening
its value or choosing another model, central branch, generic mark or target
mark. Existential elimination/reintroduction keeps the same g,U and same
hCart. The exact old branch provenance comes from the actual branch choice
occurring in its own numerical hypothesis. -/
namespace BiranII.OriginalNumericalGluingSameVGWithDirectionAndSquare
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private abbrev Pair := Expr × Expr
private abbrev Env := Array (Name × Expr)

private def sameName (a b : Name) : Bool :=
  a == b || a == Name.mkSimple ("_" ++ b.toString) ||
    b == Name.mkSimple ("_" ++ a.toString)

private def findLocal (env : Env) (n : Name) : MetaM Expr := do
  for (m,x) in env.reverse do
    if sameName m n then return x
  throwError "Missing original actual outer operand {n}"

private partial def stripLets (t : Expr) : Expr :=
  match t.consumeMData with
  | .letE _ _ v b _ => stripLets (b.instantiate1 v)
  | e => e

private def closeOne (x : Expr) (t p : Expr) : MetaM Pair := do
  return (← mkForallFVars #[x] t (usedLetOnly := false) (generalizeNondepLet := false),
    ← mkLambdaFVars #[x] p (usedLetOnly := false) (generalizeNondepLet := false))

private def andPair (a pa b pb : Expr) : Pair :=
  (mkApp2 (mkConst ``And) a b, mkAppN (mkConst ``And.intro) #[a,b,pa,pb])

private def splitAnd (t p : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let t := stripLets t
  unless t.getAppFn.isConstOf ``And do throwError "Expected actual VG conjunction"
  let a := t.getAppArgs
  return (a[0]!,a[1]!,Expr.proj ``And 0 p,Expr.proj ``And 1 p)

-- Transform the exact existential by elimination and reintroduction of
-- the very same witness, not by Classical.choose of a stronger property.
private def mapExists (t p : Expr)
    (go : Expr → Expr → Expr → MetaM Pair) : MetaM Pair := do
  let t := stripLets t
  unless t.getAppFn.isConstOf ``Exists do throwError "Expected actual VG existential"
  let as := t.getAppArgs
  let .lam n dom body bi := as[1]!.consumeMData
    | throwError "Original VG existential predicate is not a lambda"
  withLocalDecl n bi dom fun x =>
    withLocalDeclD `actualVGBody (body.instantiate1 x) fun hx => do
      let (ty,pf) ← go x (body.instantiate1 x) hx
      if (Lean.collectFVars {} ty).fvarSet.contains hx.fvarId! then
        throwError "New terminal depends on discarded existential proof"
      let pred ← mkLambdaFVars #[x] ty
      let lv := t.getAppFn.constLevels!
      let out := mkApp2 (mkConst ``Exists lv) dom pred
      let fn ← mkLambdaFVars #[x,hx] pf
      let proof := mkAppN (mkConst ``Exists.imp lv) #[dom,as[1]!,pred,fn,p]
      return (out,proof)

private partial def keepLeft (n : Nat) (t p : Expr)
    (go : Expr → Expr → MetaM Pair) : MetaM Pair := do
  if n == 0 then go t p
  else
    let (a,b,ha,hb) ← splitAnd t p
    let (c,hc) ← keepLeft (n-1) b hb go
    return andPair a ha c hc

private partial def keepPrefix (n : Nat) (env : Env) (t p : Expr)
    (go : Env → Expr → Expr → MetaM Pair) : MetaM Pair := do
  match t.consumeMData with
  | .letE m dom v body _ =>
    withLetDecl m dom v (fun x => do
      let (a,h) ← keepPrefix n (env.push (m.eraseMacroScopes,x)) (body.instantiate1 x) p go
      closeOne x a h) (nondep := false)
  | .forallE m dom body bi =>
    if n == 0 then go env t p
    else withLocalDecl m bi dom fun x => do
      let (a,h) ← keepPrefix (n-1) (env.push (m.eraseMacroScopes,x))
        (body.instantiate1 x) (mkApp p x) go
      closeOne x a h
  | _ =>
    unless n == 0 do throwError "Original VG target prefix changed"
    go env t p

-- Read the central nef predicate before any weight is opened, as in the
-- already checked explicit-branch donor. No use of a different branch.
private partial def centralNefDomain (t : Expr) (n : Nat) : MetaM Expr := do
  match t.consumeMData with
  | .forallE _ dom b bi =>
    if !bi.isInstImplicit && n == 3 then return dom
    else centralNefDomain b (if bi.isInstImplicit then n else n+1)
  | .letE _ _ v b _ => centralNefDomain (b.instantiate1 v) n
  | _ => throwError "Original VG terminal has no actual all-real central nef input"

private def projectionBase (e : Expr) (field : Name) (idx tail : Nat) : MetaM Expr := do
  let e := stripLets e
  let as := e.getAppArgs
  match e.getAppFn with
  | .proj st i b =>
    unless st == ``BiranII.NativeDncPrimeBranchSpecialization.NativeDncPrimeBranch &&
        i == idx && as.size == tail do
      throwError "Original VG branch projection changed"
    return b
  | h =>
    unless h.isConstOf field && as.size > tail do
      throwError "Original VG branch projection absent"
    return as[as.size-tail-1]!

private partial def actualLetValue (e : Expr) : MetaM Expr := do
  let e := stripLets e
  if e.isFVar then
    if let some v := (← e.fvarId!.getDecl).value? (allowNondep := true) then
      actualLetValue v
    else pure e
  else pure e

-- Return the actual old Cartier proof and the rest of the exact same old
-- branch provenance. The choose_spec is on the branch already used by
-- the numerical terminal, not on a new or strengthened existence claim.
private def actualOldProvenance (qTy : Expr) : MetaM (Expr × Expr × Expr) := do
  let h ← centralNefDomain qTy 0
  let .forallE _ _ b _ := stripLets h
    | throwError "Actual central nef is not indexed by the branch"
  let b := stripLets b
  let as := b.getAppArgs
  unless b.getAppFn.isConstOf ``BiranII.NativeGeometricGenericMarkedModelNefDetectors.ActualNativeRealClosedCurveTest &&
      as.size == 6 do
    throwError "Original actual native curve test absent"
  let gr ← projectionBase as[3]! ``BiranII.NativeDncPrimeBranchSpecialization.NativeDncPrimeBranch.ground 1 0
  let cl ← projectionBase as[4]! ``BiranII.NativeDncPrimeBranchSpecialization.NativeDncPrimeBranch.classAt 3 3
  let .app g (.bvar 0) := gr.consumeMData
    | throwError "Actual ground branch label not the original binder"
  let .app c (.bvar 0) := cl.consumeMData
    | throwError "Actual class branch label not the original binder"
  let branch ← actualLetValue g
  let other ← actualLetValue c
  unless !branch.hasLooseBVars && !other.hasLooseBVars do
    throwError "Central branch depends on unopened real weights"
  unless branch == other do
    unless ← isDefEq branch other do
      throwError "Ground and class refer to different original branches"
  let ba := branch.getAppArgs
  unless branch.getAppFn.isConstOf ``Classical.choose && ba.size == 3 do
    throwError "Original branch is not the checked actual chosen family"
  let .lam _ _ body _ := ba[1]!.consumeMData
    | throwError "Original branch witness predicate absent"
  let pt := stripLets (body.instantiate1 branch)
  let pp := mkAppN (mkConst ``Classical.choose_spec branch.getAppFn.constLevels!) ba
  let (ot,_,op,_) ← splitAnd pt pp
  let ot := stripLets ot
  let oa := ot.getAppArgs
  unless ot.getAppFn.isConstOf ``Exists && oa.size == 2 do
    throwError "Actual old marked provenance existential absent"
  let .lam _ _ tail _ := oa[1]!.consumeMData
    | throwError "Actual old Cartier witness binder absent"
  let lv := ot.getAppFn.constLevels!
  let cart := mkAppN (mkConst ``Classical.choose lv) #[oa[0]!,oa[1]!,op]
  let rest := mkAppN (mkConst ``Classical.choose_spec lv) #[oa[0]!,oa[1]!,op]
  return (cart,tail.instantiate1 cart,rest)

-- The only enumeration that may differ computationally is the Sigma sum on
-- the NEW marked blowup. Read the actual local D value from each of the two
-- terminals rather than guessing which Fintype was chosen in the detector.
private def sumCarrier (v : Expr) : MetaM (Expr × Nat × Expr) := do
  let v := v.consumeMData
  let args := v.getAppArgs
  if args.isEmpty then throwError "Marked real divisor is not a sum with its pullback"
  let tail := args.back!.consumeMData
  unless tail.getAppFn.isConstOf ``Finset.sum do
    throwError "Original marked real divisor changed its outer finite sum"
  let a := tail.getAppArgs
  let some j := a.findIdx? (fun q => q.consumeMData.getAppFn.isConstOf ``Finset.univ &&
                                      q.consumeMData.getAppArgs.size == 2)
    | throwError "No literal full Fintype carrier in the marked real divisor"
  return (tail,j,a[j]!.consumeMData)

-- Read the ordered sum in the actual VG divisor. It must be
-- determined before any weights are supplied.
private def targetFintype (qTy : Expr) : MetaM Expr := do
  let mut cur := qTy
  for _ in [:3] do
    let .forallE _ _ b _ := stripLets cur
      | throwError "Original three weights absent"
    cur := b
  let .letE _ _ d _ _ := cur.consumeMData
    | throwError "Original marked real divisor absent"
  let (_,_,a) ← sumCarrier d
  let ft := a.getAppArgs[1]!
  if ft.hasLooseBVars then throwError "Enumeration depends on real weights"
  return ft

-- Open the eight square witnesses and then compare both divisors
-- using the very same weight variables.
private partial def verifyDivisor (s r : Expr) (k : Nat) : MetaM Unit := do
  if k > 3 then
    let e ← whnf s
    unless e.getAppFn.isConstOf ``Exists && e.getAppNumArgs == 2 do
      throwError "Missing geometric square witness"
    let p := e.getAppArgs[1]!
    withLocalDeclD `geometric e.getAppArgs[0]! fun x =>
      verifyDivisor (mkApp p x).headBeta r (k-1)
  else if k > 0 then
    let .forallE n dom b bi := stripLets s
      | throwError "Missing weight in square"
    let .forallE _ dom' r' _ := stripLets r
      | throwError "Missing weight in target"
    unless ← isDefEq dom dom' do throwError "Different weight domains"
    withLocalDecl n bi dom fun x =>
      verifyDivisor (b.instantiate1 x) (r'.instantiate1 x) (k-1)
  else
    let .letE _ _ old b _ := s.consumeMData
      | throwError "Missing old divisor in square"
    let .letE _ dom ds _ _ := (b.instantiate1 old).consumeMData
      | throwError "Missing new divisor in square"
    let .letE _ dom' dr _ _ := r.consumeMData
      | throwError "Missing new divisor in VG terminal"
    unless ← isDefEq dom dom' do throwError "Inconsistent marked Picard space"
    unless ← isDefEq ds dr do throwError "Different target divisors"
    pure ()

private def completeCartier (square : Name) (env : Env)
    (hNew hm hCart qTy qPf : Expr) : MetaM Pair := do
  let (hCartOld,oldTy,oldPf) ← actualOldProvenance qTy
  let m ← actualLetValue (← findLocal env `m)
  let ftS ← targetFintype qTy
  let fixed ← mkAppM square #[← findLocal env `π,← findLocal env `hProjective,
    ← findLocal env `p,← findLocal env `hbase,← findLocal env `hDistinct,
    m,hm,hNew,ftS]
  let sq := mkApp2 fixed hCartOld hCart
  let sqTy ← inferType sq
  verifyDivisor sqTy qTy 11
  -- Keep the actual old-model/class readback and the same target's
  -- complete original nef/strict/zero terminal; the square is independent.
  let (both,bothPf) := andPair qTy qPf sqTy sq
  return andPair oldTy oldPf both bothPf

private def targetView (square : Name) (env : Env) (t p : Expr) : MetaM Pair :=
  keepPrefix 3 env t p fun env t p => do
    let (aTy,rest,ha,hr) ← splitAnd t p
    let (bt,ex,hb,he) ← splitAnd rest hr
    let (out,hout) ← mapExists ex he fun hCart qTy qPf =>
      completeCartier square env ha hb hCart qTy qPf
    let (r,pr) := andPair bt hb out hout
    return andPair aTy ha r pr

private def terminal (square : Name) (env : Env) (t p : Expr) : MetaM Pair :=
  mapExists t p fun _ t p =>
    mapExists t p fun _ t p =>
      -- The first conjunct is the checked same-branch printed coordinate
      -- provenance; the following six are the unchanged original VG facts.
      keepLeft 7 t p fun t p => targetView square env t p

-- Abstract the entire outer telescope in one pass. The output body
-- contains the complete marked degeneration and its chosen branch.
private partial def openOriginal (square : Name) (env : Env)
    (t p : Expr) : MetaM Pair := do
  match t.consumeMData with
  | .forallE n dom b bi =>
    withLocalDecl n bi dom fun x =>
      openOriginal square (env.push (n.eraseMacroScopes,x)) (b.instantiate1 x) (mkApp p x)
  | .letE n dom v b _ =>
    withLetDecl n dom v (fun x =>
      openOriginal square (env.push (n.eraseMacroScopes,x)) (b.instantiate1 x) p)
      (nondep := false)
  | x =>
    let (a,h) ← terminal square env x p
    let xs := env.map Prod.snd
    let a ← instantiateMVars a
    let h ← instantiateMVars h
    let lc ← getLCtx
    -- The old theorem returns a telescope of lets before the first
    -- existential. Close the implication in the same telescope before
    -- applying it. Expanding just one side forces enormous reductions
    -- through the chosen geometric model in the kernel.
    let mut before := #[]
    let mut tail := #[]
    for x in xs do
      if (lc.get! x.fvarId!).isLet then tail := tail.push x
      else
        before := (before ++ tail).push x
        tail := #[]
    unless h.isApp && h.appArg! == p do
      throwError "Expected the original gluing theorem as the major premise"
    -- Store both predicates literally, so that the kernel checks each
    -- beta conversion before the local definitions are expanded.
    let cut ← withLocalDeclD `oldConclusion x fun hv =>
      mkLambdaFVars #[hv] (mkApp2 (mkConst ``id [.zero]) a (mkApp h.appFn! hv))
    let fn := lc.mkLambda tail cut false false
    return (lc.mkForall xs a false false, lc.mkLambda before (mkApp fn p) false false)

/-- The outer theorem is applied, never unfolded or regenerated. The literal proof uses its own
outer and literal square donor. -/
def buildSameVGWithDirectionAndSquare (outer square : Name) : MetaM (List Name × Expr × Expr) := do
  let d ← getConstInfo outer
  let p := mkConst outer (d.levelParams.map Level.param)
  let (ty,pf) ← openOriginal square #[] d.type p
  let ty ← instantiateMVars ty
  let pf ← instantiateMVars pf
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
      !pf.hasFVar && !pf.hasLooseBVars && !pf.hasMVar do
    throwError "Original actual same VG square expression is not closed"
  -- addDecl kernel-checks the closed theorem against its complete type.
  -- Share subterms across the two closed trees before kernel checking.
  let (out,term) := Lean.ShareCommon.shareCommon (ty,pf)
  return (d.levelParams,out,term)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
run_cmd do
  let (ls,t,p) ← liftTermElabM <| buildSameVGWithDirectionAndSquare
    ``BiranII.OriginalNumericalGluingVeryGeneralWithDirection.actual_original_numerical_gluing_very_general_with_direction
    ``BiranII.OriginalNumericalGluingSameVGActualSquare.actual_square_for_fixed_cartiers
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalNumericalGluingSameVGWithDirectionAndSquare.actual_original_numerical_gluing_very_general_with_direction_and_square
    levelParams := ls,type := t,value := p })

end BiranII.OriginalNumericalGluingSameVGWithDirectionAndSquare
