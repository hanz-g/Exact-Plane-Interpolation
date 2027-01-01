import BiranIIPhysicalCornerLocalContinuation
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Open both dependent family statements with the same sequence of witnesses, retaining the
corresponding hypotheses at each step. -/
namespace BiranII.PhysicalCornerStagedRepacking
open Lean Lean.Meta Lean.Elab Command
open BiranII.PhysicalCornerLocalContinuationSchema
set_option autoImplicit false

private def fieldNames : Array Name :=
  #[`hProper,`hEt,`hRead,`hEtCommon,`hRegT,`hβr,`hr,`hM,`hAxes,
    `he,`hGoodD,`hδ,`hCover,`hOverlap,`hEach,`hEtBase,`hPointE,`hGood,
    `hα,`hPoint,`hOpen,`hFlat,`hGproper,`hFproper,`hGflat,`hTflat,`hrZ]

private def witnessName (n : Name) : Name :=
  match n.eraseMacroScopes with
  | `_hForeign => `hForeign
  | `_hED => `hED
  | m => m

def actualFamilyApp (xs : Array Expr) : MetaM (Expr × Expr) := do
  let nm := ``BiranII.OriginalPhysicalSelectedFamilyProperFlatFromAffineMarks.actual_original_physical_selected_family_proper_flat_from_affine_marks
  let c ← getConstInfo nm
  let mut e := mkConst nm (c.levelParams.map Level.param)
  let mut ty := c.type
  while ty.consumeMData.isForall do
    let .forallE n dom body bi := ty.consumeMData | throwError "Expected B4A outer forall"
    let arg ←
      if bi == .instImplicit then synthInstance dom
      else if n.eraseMacroScopes == `hDir then
        mkAppM ``BiranII.NativeSelectedMarkedDirectionCorner.actual_native_sigma_direction_pairwise
          #[← physicalLocalLookup xs `P,← physicalLocalLookup xs `_hInj]
      else physicalLocalLookup xs n
    e := mkApp e arg
    ty := body.instantiate1 arg
  pure (e,ty)

private partial def repackUntil (a b p : Expr) (args : Array Expr) (j nw stopJ stopW : Nat)
    (next : Option Name) : MetaM Expr := do
  if let some nextName := next then
    if j == stopJ && nw == stopW then
      let h ← getConstInfo nextName
      return mkAppN (mkConst nextName (h.levelParams.map Level.param)) (args.push p)
  let a := a.consumeMData
  let b := b.consumeMData
  match a with
  | .letE n ty val body _ =>
    withLetDecl n ty val fun x => do
      let q ← match b with
        | .letE n' _ _ body' _ =>
          if n.eraseMacroScopes == n'.eraseMacroScopes then
            repackUntil (body.instantiate1 x) (body'.instantiate1 x) p args j nw stopJ stopW next
          else repackUntil (body.instantiate1 x) b p args j nw stopJ stopW next
        | _ => repackUntil (body.instantiate1 x) b p args j nw stopJ stopW next
      mkLambdaFVars #[x] q (generalizeNondepLet := false)
  | _ =>
    match b with
    | .letE _ _ val body _ => repackUntil a (body.instantiate1 val) p args j nw stopJ stopW next
    | _ =>
      if a.getAppFn.isConstOf ``Exists then
        let aa := a.getAppArgs
        let .lam n ty body _ := aa[1]!.consumeMData
          | throwError "Expected exact original physical existential"
        if n.eraseMacroScopes == `vE then
          unless next.isNone do throwError "Missing intended intermediate physical cut"
          unless j == fieldNames.size && nw == 14 && b.isForall do
            throwError "Original physical terminal shape differs from checked B8C1"
          let localName := ``BiranII.PhysicalCornerLocalContinuation.actual_physical_corner_local_continuation
          let h ← getConstInfo localName
          pure (mkAppN (mkConst localName (h.levelParams.map Level.param)) (args.push p))
        else
          unless b.getAppFn.isConstOf ``Exists do
            throwError "Actual B4A did not give original witness {n}"
          let bb := b.getAppArgs
          let .lam n' ty' body' _ := bb[1]!.consumeMData
            | throwError "Expected actual B4A witness type"
          unless witnessName n == witnessName n' do
            throwError "Actual common witness name mismatch: {n}, {n'}"
          withLocalDeclD (witnessName n) ty fun x =>
            withLocalDeclD `actualFamilyWitnessProof (body'.instantiate1 x) fun hx => do
              let sub ← repackUntil (body.instantiate1 x) (body'.instantiate1 x) hx
                (args.push x) j (nw+1) stopJ stopW next
              let packed := mkAppN (mkConst ``Exists.intro [← getLevel ty]) #[aa[0]!,aa[1]!,x,sub]
              let branch ← mkLambdaFVars #[x,hx] packed
              pure (mkAppN (mkConst ``Exists.elim [← getLevel ty'])
                #[bb[0]!,bb[1]!,a,p,branch])
      else if a.getAppFn.isConstOf ``And then
        unless b.getAppFn.isConstOf ``And && j < fieldNames.size do
          throwError "Actual original family conjunction mismatch at {j}"
        let aa := a.getAppArgs
        let bb := b.getAppArgs
        let hleft := mkAppN (mkConst ``And.left) #[bb[0]!,bb[1]!,p]
        let hright := mkAppN (mkConst ``And.right) #[bb[0]!,bb[1]!,p]
        withLetDecl fieldNames[j]! aa[0]! hleft fun hl =>
          withLetDecl `actualRemainingFamilyProof bb[1]! hright fun hr => do
            let sub ← repackUntil aa[1]! bb[1]! hr (args.push hl) (j+1) nw stopJ stopW next
            let out := mkAppN (mkConst ``And.intro) #[aa[0]!,aa[1]!,hl,sub]
            mkLambdaFVars #[hl,hr] out (generalizeNondepLet := false)
      else
        throwError "Unexpected exact physical family prefix at {j},{nw}"

private partial def withFamilyCut (a b : Expr) (xs args : Array Expr) (j nw cutJ cutW : Nat)
    (k : Array Expr → Array Expr → Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  if j == cutJ && nw == cutW then return ← k xs args a b
  let a := a.consumeMData
  let b := b.consumeMData
  match a with
  | .letE n ty val body _ =>
    withLetDecl n ty val fun x =>
      match b with
      | .letE n' _ _ body' _ =>
        if n.eraseMacroScopes == n'.eraseMacroScopes then
          withFamilyCut (body.instantiate1 x) (body'.instantiate1 x) (xs.push x) args j nw cutJ cutW k
        else withFamilyCut (body.instantiate1 x) b (xs.push x) args j nw cutJ cutW k
      | _ => withFamilyCut (body.instantiate1 x) b (xs.push x) args j nw cutJ cutW k
  | _ =>
    match b with
    | .letE _ _ val body _ => withFamilyCut a (body.instantiate1 val) xs args j nw cutJ cutW k
    | _ =>
      if a.getAppFn.isConstOf ``Exists then
        let aa := a.getAppArgs
        let .lam n ty body _ := aa[1]!.consumeMData
          | throwError "Expected raw actual family existential at cut"
        unless n.eraseMacroScopes != `vE && b.getAppFn.isConstOf ``Exists do
          throwError "Requested physical cut is beyond exact available prefix"
        let bb := b.getAppArgs
        let .lam n' _ body' _ := bb[1]!.consumeMData
          | throwError "Expected exact B4A witness at cut"
        unless witnessName n == witnessName n' do
          throwError "Original physical witness name diverged at cut: {n},{n'}"
        withLocalDeclD (witnessName n) ty fun x =>
          withFamilyCut (body.instantiate1 x) (body'.instantiate1 x) (xs.push x) (args.push x)
            j (nw+1) cutJ cutW k
      else if a.getAppFn.isConstOf ``And then
        unless b.getAppFn.isConstOf ``And && j < fieldNames.size do
          throwError "Original physical conjunction diverged at cut {j}"
        let aa := a.getAppArgs
        let bb := b.getAppArgs
        withLocalDeclD fieldNames[j]! aa[0]! fun x =>
          withFamilyCut aa[1]! bb[1]! (xs.push x) (args.push x) (j+1) nw cutJ cutW k
      else throwError "Unexpected physical family cut prefix {j},{nw}"

private partial def withOldCutPrefix (a : Expr) (xs args : Array Expr) (b4 : Expr)
    (cutJ cutW : Nat) (k : Array Expr → Array Expr → Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  match a.consumeMData with
  | .letE n ty val body _ =>
    withLetDecl n ty val fun x =>
      withOldCutPrefix (body.instantiate1 x) (xs.push x) args b4 cutJ cutW k
  | .forallE n ty body bi =>
    withLocalDecl n bi ty fun x =>
      withOldCutPrefix (body.instantiate1 x) (xs.push x) (args.push x) b4 cutJ cutW k
  | t =>
    let fam ← physicalFamilyResultType b4 xs
    withFamilyCut t fam xs args 0 0 cutJ cutW k

def withExactPhysicalCut (cutJ cutW : Nat)
    (k : Array Expr → Array Expr → Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  let schema := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail_statement
  let b4Name := ``BiranII.OriginalPhysicalSelectedFamilyProperFlatFromAffineMarks.actual_original_physical_selected_family_proper_flat_from_affine_marks
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact held original v4A definition"
  let b4 ← getConstInfo b4Name
  unless b4.levelParams.all (fun n => d.levelParams.contains n) do
    throwError "Actual family's universes do not occur in original schema"
  forallTelescope d.type fun xs _ =>
    withOldCutPrefix (d.value.beta xs) xs xs b4.type cutJ cutW k

def proveExactPhysicalCut (cutJ cutW stopJ stopW : Nat) (next : Option Name) :
    MetaM (Expr × Expr) :=
  withExactPhysicalCut cutJ cutW fun xs args a b =>
    withLocalDeclD `actualRemainingB4AFamily b fun p => do
      let result ← repackUntil a b p args cutJ cutW stopJ stopW next
      let actualType ← mkForallFVars (xs.push p) a (generalizeNondepLet := false)
      let proof ← mkLambdaFVars (xs.push p) result (generalizeNondepLet := false)
      pure (actualType,proof)

def proveExactPhysicalTailFromCut (nextName : Name) : MetaM (Expr × Expr) := do
  let schema := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact held physical v4A definition"
  let actualType ← forallTelescope d.type fun xs _ =>
    mkForallFVars xs (d.value.beta xs)
  let (_,proof) ← withExactPhysicalCut 0 0 fun xs args a _ => do
    let (family,_) ← actualFamilyApp xs
    let next ← getConstInfo nextName
    let p := mkAppN (mkConst nextName (next.levelParams.map Level.param)) (args.push family)
    let localType ← mkForallFVars xs a (generalizeNondepLet := false)
    let proof ← mkLambdaFVars xs p (generalizeNondepLet := false)
    pure (localType,proof)
  pure (actualType,proof)

end BiranII.PhysicalCornerStagedRepacking
