import BiranIIOriginalPhysicalSelectedFamilyFixedCornerTailStatement
import BiranIIOriginalPhysicalSelectedFamilyProperFlatFromAffineMarks
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Extract the type of the local continuation up to the selected vertical witness vE. Both
family statements use the same witnesses. -/
namespace BiranII.PhysicalCornerLocalContinuationSchema
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

def physicalLocalLookup (xs : Array Expr) (n : Name) : MetaM Expr := do
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    if d.userName.eraseMacroScopes == n.eraseMacroScopes then
      return x
  throwError "Missing exact physical continuation variable {n}"

partial def physicalFamilyResultType (raw : Expr) (xs : Array Expr) : MetaM Expr := do
  match raw.consumeMData with
  | .forallE n ty body bi =>
    let arg ←
      if bi == .instImplicit then synthInstance ty
      else if n.eraseMacroScopes == `hDir then
        mkAppM ``BiranII.NativeSelectedMarkedDirectionCorner.actual_native_sigma_direction_pairwise
          #[← physicalLocalLookup xs `P,← physicalLocalLookup xs `_hInj]
      else physicalLocalLookup xs n
    physicalFamilyResultType (body.instantiate1 arg) xs
  | t => pure t

private def physicalFieldNames : Array Name :=
  #[`hProper,`hEt,`hRead,`hEtCommon,`hRegT,`hβr,`hr,`hM,`hAxes,
    `he,`hGoodD,`hδ,`hCover,`hOverlap,`hEach,`hEtBase,`hPointE,`hGood,
    `hα,`hPoint,`hOpen,`hFlat,`hGproper,`hFproper,`hGflat,`hTflat,`hrZ]

private def physicalWitnessName (n : Name) : Name :=
  match n.eraseMacroScopes with
  | `_hForeign => `hForeign
  | `_hED => `hED
  | m => m

partial def withPhysicalFamilyPair (a b : Expr) (xs : Array Expr) (j : Nat) (nw : Nat)
    (k : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  let a := a.consumeMData
  let b := b.consumeMData
  match a with
  | .letE n ty val body _ =>
    withLetDecl n ty val (fun x =>
      match b with
      | .letE n' _ _ body' _ =>
        if n.eraseMacroScopes == n'.eraseMacroScopes then
          withPhysicalFamilyPair (body.instantiate1 x) (body'.instantiate1 x) (xs.push x) j nw k
        else
          withPhysicalFamilyPair (body.instantiate1 x) b (xs.push x) j nw k
      | _ => withPhysicalFamilyPair (body.instantiate1 x) b (xs.push x) j nw k)
  | _ =>
    match b with
    | .letE _ _ val body _ =>
      withPhysicalFamilyPair a (body.instantiate1 val) xs j nw k
    | _ =>
      if a.getAppFn.isConstOf ``Exists then
        let aa := a.getAppArgs
        let .lam n ty body _ := aa[1]!.consumeMData
          | throwError "Expected literal original existential family binder"
        if n.eraseMacroScopes == `vE then
          unless j == physicalFieldNames.size && nw == 14 && b.isForall do
            throwError "Unexpected original physical endpoint: {j} fields, {nw} witnesses"
          withLocalDeclD `hAll b (fun hAll => k (xs.push hAll) a)
        else
          unless b.getAppFn.isConstOf ``Exists do
            throwError "Original B4A witness is not existential at {n}"
          let bb := b.getAppArgs
          let .lam n' _ body' _ := bb[1]!.consumeMData
            | throwError "Expected literal actual B4A family binder"
          unless physicalWitnessName n == physicalWitnessName n' do
            throwError "Original family witness names differ: {n}, {n'}"
          withLocalDeclD (physicalWitnessName n) ty (fun x =>
            withPhysicalFamilyPair (body.instantiate1 x) (body'.instantiate1 x) (xs.push x) j (nw+1) k)
      else if a.getAppFn.isConstOf ``And then
        unless b.getAppFn.isConstOf ``And && j < physicalFieldNames.size do
          throwError "Original family conjunction diverged at {j}"
        let aa := a.getAppArgs
        let bb := b.getAppArgs
        withLocalDeclD physicalFieldNames[j]! aa[0]! (fun x =>
          withPhysicalFamilyPair aa[1]! bb[1]! (xs.push x) (j+1) nw k)
      else
        throwError "Unexpected raw actual family prefix at {j}, {nw}"

partial def withPhysicalOldPrefix (a : Expr) (xs : Array Expr)
    (b4 : Expr) (k : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  match a.consumeMData with
  | .letE n ty val body _ =>
    withLetDecl n ty val (fun x => withPhysicalOldPrefix (body.instantiate1 x) (xs.push x) b4 k)
  | .forallE n ty body bi =>
    withLocalDecl n bi ty (fun x => withPhysicalOldPrefix (body.instantiate1 x) (xs.push x) b4 k)
  | t =>
    let fam ← physicalFamilyResultType b4 xs
    withPhysicalFamilyPair t fam xs 0 0 k

def withExactPhysicalContinuation (k : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  let schema := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail_statement
  let b4Name := ``BiranII.OriginalPhysicalSelectedFamilyProperFlatFromAffineMarks.actual_original_physical_selected_family_proper_flat_from_affine_marks
  let .defnInfo d ← getConstInfo schema | throwError "Expected accepted exact physical v4A proposition"
  let b4 ← getConstInfo b4Name
  unless b4.levelParams.all (fun n => d.levelParams.contains n) do
    throwError "Actual B4A universes do not occur in original v4A"
  forallTelescope d.type fun xs _ => withPhysicalOldPrefix (d.value.beta xs) xs b4.type k

run_cmd do
  let schema := ``BiranII.OriginalPhysicalSelectedFamilyFixedCornerTail.actual_physical_selected_corner_tail_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected actual physical v4A definition"
  let localProp ← liftTermElabM <| withExactPhysicalContinuation fun xs result =>
    mkForallFVars xs result (generalizeNondepLet := false)
  liftCoreM <| addDecl (.defnDecl {
    name := `BiranII.PhysicalCornerLocalContinuationSchema.actual_physical_corner_local_continuation_statement
    levelParams := d.levelParams
    type := mkSort Level.zero
    value := localProp
    hints := .abbrev
    safety := .safe })
end BiranII.PhysicalCornerLocalContinuationSchema
