import BiranIIOriginalPhysicalSelectedFamilyFixedGeometricCornerLiteralStatement
import BiranIIOriginalPhysicalSelectedFamilyFixedCornerTail
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Repack the original common marked old-selection and actual second physical tail using the
independently elaborated full raw statement. The old result removes only the final tail after
bestCorner, not any of the old witnesses or numerical/marked-direction clauses. All term and
type construction is independently checked by addDecl in each small continuation module. -/
namespace BiranII.PhysicalFinalOldTailRepacking
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

def fullCornerSchemaName : Name :=
  ``AuditBiranIIOriginalPhysicalSelectedFamilyFixedGeometricCornerLiteral.literal_original_physical_selected_family_fixed_geometric_corner_statement

private def fields : Array Name :=
  #[`hCount,`hInj,`hNon,`hMotion,`hCodim,`hNums]

/-- Drop the last conjunct (the genuine second physical tail). The full
old-selection proposition including bestCorner and the actual moved
marks is unchanged before that conjunct. -/
private partial def oldOnly (a : Expr) (j nw : Nat) : MetaM Expr := do
  let a := a.consumeMData
  match a with
  | .letE n ty val body nd =>
    pure (.letE n ty val (← oldOnly body j nw) nd)
  | _ =>
    if a.getAppFn.isConstOf ``Exists then
      unless nw < 7 do throwError "Unexpected extra old witness"
      let aa := a.getAppArgs
      let .lam n ty body bi := aa[1]!.consumeMData
        | throwError "Expected exact old existential binder"
      pure (mkAppN a.getAppFn #[aa[0]!, .lam n ty (← oldOnly body j (nw+1)) bi])
    else if a.getAppFn.isConstOf ``And then
      let aa := a.getAppArgs
      if j == 6 && nw == 7 then return aa[0]!
      unless j < fields.size do throwError "Unexpected extra old field at {j},{nw}"
      pure (mkAppN (mkConst ``And) #[aa[0]!, ← oldOnly aa[1]! (j+1) nw])
    else
      throwError "Original full physical old prefix shape diverged at {j},{nw}"

private def actualTailApp (args : Array Expr) (p : Expr) (outer : Nat) : MetaM Expr := do
  let tailSchema := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail_statement
  let .defnInfo d ← getConstInfo tailSchema | throwError "Expected actual v4A tail schema"
  let ec ← forallTelescope d.type fun ys _ => pure ys.size
  unless ec == outer && args.size == outer + 13 do
    throwError "Actual old-to-tail argument count differs: {ec}/{outer}, {args.size}"
  let tail := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail
  let h ← getConstInfo tail
  let mut tailArgs := args.extract 0 outer
  -- rOld, ePold, eRold, eTraceOld, hGeomOld, hFin, hCount, P, hInj,
  -- hCodim and hNums, then the same hBest. hNon/hMotion are retained
  -- in the original full conclusion, not required by the strict E tail.
  for i in #[0,1,2,3,4,5,6,7,8,11,12] do
    tailArgs := tailArgs.push args[outer+i]!
  pure (mkAppN (mkConst tail (h.levelParams.map Level.param)) (tailArgs.push p))

private partial def repackUntil (a p : Expr) (args : Array Expr) (outer j nw stopJ stopW : Nat)
    (next : Option Name) : MetaM Expr := do
  if let some nextName := next then
    if j == stopJ && nw == stopW then
      let h ← getConstInfo nextName
      return mkAppN (mkConst nextName (h.levelParams.map Level.param)) (args.push p)
  let a := a.consumeMData
  match a with
  | .letE n ty val body _ =>
    withLetDecl n ty val fun x => do
      let q ← repackUntil (body.instantiate1 x) p args outer j nw stopJ stopW next
      mkLambdaFVars #[x] q (generalizeNondepLet := false)
  | _ =>
    if a.getAppFn.isConstOf ``Exists then
      unless nw < 7 do throwError "Unexpected old-family witness at {j},{nw}"
      let aa := a.getAppArgs
      let .lam n ty body _ := aa[1]!.consumeMData
        | throwError "Expected actual old witness binder"
      let b ← oldOnly a j nw
      let bb := b.getAppArgs
      let .lam _ _ body' _ := bb[1]!.consumeMData
        | throwError "Expected old selection witness binder"
      withLocalDeclD n ty fun x =>
        withLocalDeclD `actualOldWitnessProof (body'.instantiate1 x) fun hx => do
          let sub ← repackUntil (body.instantiate1 x) hx (args.push x) outer j (nw+1) stopJ stopW next
          let packed := mkAppN (mkConst ``Exists.intro [← getLevel ty]) #[aa[0]!,aa[1]!,x,sub]
          let branch ← mkLambdaFVars #[x,hx] packed
          pure (mkAppN (mkConst ``Exists.elim [← getLevel ty]) #[bb[0]!,bb[1]!,a,p,branch])
    else if a.getAppFn.isConstOf ``And then
      let aa := a.getAppArgs
      if j == 6 && nw == 7 then
        unless next.isNone do throwError "Missed intended old-selection cut"
        let tail ← actualTailApp args p outer
        return mkAppN (mkConst ``And.intro) #[aa[0]!,aa[1]!,p,tail]
      unless j < fields.size do throwError "Unexpected original old conjunction at {j},{nw}"
      let b ← oldOnly a j nw
      let bb := b.getAppArgs
      let hleft := mkAppN (mkConst ``And.left) #[bb[0]!,bb[1]!,p]
      let hright := mkAppN (mkConst ``And.right) #[bb[0]!,bb[1]!,p]
      withLetDecl fields[j]! aa[0]! hleft fun hl =>
        withLetDecl `actualRemainingOldProof bb[1]! hright fun hr => do
          let sub ← repackUntil aa[1]! hr (args.push hl) outer (j+1) nw stopJ stopW next
          let out := mkAppN (mkConst ``And.intro) #[aa[0]!,aa[1]!,hl,sub]
          mkLambdaFVars #[hl,hr] out (generalizeNondepLet := false)
    else
      throwError "Unexpected exact old-selection prefix at {j},{nw}"

private partial def withCut (a : Expr) (xs args : Array Expr) (j nw cutJ cutW : Nat)
    (k : Array Expr → Array Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  if j == cutJ && nw == cutW then return ← k xs args a
  let a := a.consumeMData
  match a with
  | .letE n ty val body _ =>
    withLetDecl n ty val fun x =>
      withCut (body.instantiate1 x) (xs.push x) args j nw cutJ cutW k
  | _ =>
    if a.getAppFn.isConstOf ``Exists then
      unless nw < 7 do throwError "Requested cut is beyond old roster"
      let aa := a.getAppArgs
      let .lam n ty body _ := aa[1]!.consumeMData
        | throwError "Expected exact old witness at cut"
      withLocalDeclD n ty fun x =>
        withCut (body.instantiate1 x) (xs.push x) (args.push x) j (nw+1) cutJ cutW k
    else if a.getAppFn.isConstOf ``And then
      unless j < fields.size do throwError "Requested cut beyond actual hBest"
      let aa := a.getAppArgs
      withLocalDeclD fields[j]! aa[0]! fun x =>
        withCut aa[1]! (xs.push x) (args.push x) (j+1) nw cutJ cutW k
    else throwError "Unexpected exact old roster cut at {j},{nw}"

def proveExactOldTailCut (cutJ cutW stopJ stopW : Nat) (next : Option Name) :
    MetaM (Expr × Expr) := do
  let .defnInfo d ← getConstInfo fullCornerSchemaName | throwError "Expected accepted full literal raw D"
  forallTelescope d.type fun outer _ =>
    withCut (d.value.beta outer) outer outer 0 0 cutJ cutW fun xs args a => do
      let b ← oldOnly a cutJ cutW
      withLocalDeclD `actualRemainingOldProof b fun p => do
        let result ← repackUntil a p args outer.size cutJ cutW stopJ stopW next
        let actualType ← mkForallFVars (xs.push p) a (generalizeNondepLet := false)
        let proof ← mkLambdaFVars (xs.push p) result (generalizeNondepLet := false)
        pure (actualType,proof)

def proveExactFullOriginalPhysicalCorner (firstCut oldSelection : Name) : MetaM (Expr × Expr) := do
  let .defnInfo d ← getConstInfo fullCornerSchemaName | throwError "Expected accepted full literal raw D"
  let h ← getConstInfo oldSelection
  let c ← getConstInfo firstCut
  forallTelescope d.type fun xs _ => do
    let actualType ← mkForallFVars xs (d.value.beta xs)
    let oldProof := mkAppN (mkConst oldSelection (h.levelParams.map Level.param)) xs
    let body := mkAppN (mkConst firstCut (c.levelParams.map Level.param)) (xs.push oldProof)
    let proof ← mkLambdaFVars xs body
    pure (actualType,proof)

end BiranII.PhysicalFinalOldTailRepacking
