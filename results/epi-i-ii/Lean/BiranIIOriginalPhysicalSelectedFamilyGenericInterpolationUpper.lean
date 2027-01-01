import BiranIIPhysicalGenericTerminalLocalAssembly
import AuditBiranIIOriginalPhysicalSelectedFamilyFixedGeometricCornerLiteral

/-! Assemble the local conclusion from the 25 witnesses and 39 conjuncts of the family
statement. -/
namespace BiranII.PhysicalGenericTerminalDirectChosen
open Lean Lean.Elab Lean.Elab.Command
set_option autoImplicit false

universe u
private partial def rawForallCount (t : Expr) : Nat :=
  match t.consumeMData with
  | .forallE _ _ b _ => rawForallCount b + 1
  | .letE _ _ _ b _ => rawForallCount b
  | _ => 0

/-- Eliminate the given existential statement into a fixed proposition. -/
private theorem useWitness {α : Sort u} {p : α → Prop} {Q : Prop}
    (k : ∀ x, p x → Q) (w : ∃ x, p x) : Q := w.elim k

/-- A stored forall or let describes one binder of the current telescope. -/
private def wrap (ctx : Array Expr) (proof : Bool) (body : Expr) : Expr :=
  ctx.foldr (fun b e => match b with
    | .forallE n t _ bi => if proof then .lam n t e bi else .forallE n t e bi
    | .letE n t x _ nd => .letE n t x e nd
    | _ => e) body

private def arguments (ctx : Array Expr) : Array Expr := Id.run do
  let mut args := #[]
  for i in [:ctx.size] do
    if ctx[i]!.isForall then args := args.push (mkBVar (ctx.size-1-i))
  return args

/-- A proof of the current suffix implies the terminal conclusion. The
outer variables, including the already bound witnesses and let definitions,
are closed over in order. Each cut is a kernel-checked private theorem. -/
private def storeCut (ctx : Array Expr) (a target pr : Expr) (index : Nat)
    (ps : List Name) : CoreM Expr := do
  let name := mkPrivateName (← getEnv)
    (Name.str `BiranII.PhysicalGenericTerminalDirectChosen ("cut" ++ toString index))
  let t := wrap ctx false (.forallE `h a (target.liftLooseBVars 0 1) .default)
  let p := wrap ctx true pr
  unless !(t.hasLooseBVars || t.hasFVar || t.hasMVar || p.hasLooseBVars || p.hasFVar || p.hasMVar) do
    throwError "Open actual C5 cut {index}"
  addDecl (.thmDecl { name, levelParams := ps, type := t, value := p })
  return mkAppN (mkConst name (ps.map Level.param)) (arguments ctx)

/-- The next layer is built in a context with just the new witness (or
left conjunct). No accumulated proof of the unprocessed suffix is carried
as a variable. This also preserves all definitional local choices. -/
private partial def consume (ctx : Array Expr) (a target : Expr) (j nw : Nat)
    (next : Name) (ps : List Name) : CoreM Expr := do
  if j == 39 && nw == 25 then
    return mkAppN (mkConst next (ps.map Level.param)) (arguments ctx)
  let a := a.consumeMData
  let tq := target.liftLooseBVars 0 1
  if let .letE n ty v b nd := a then
    let k ← consume (ctx.push a) b tq j nw next ps
    return .letE n ty v k nd
  let xs := a.getAppArgs
  unless xs.size == 2 do throwError "Unexpected C5 arity at {j}/{nw}"
  let pr ← do
    if a.getAppFn.isConstOf ``Exists then
      unless nw < 25 do throwError "Unexpected C5 witness"
      let .const _ us := a.getAppFn | throwError "Expected existential"
      let .lam n ty body _ := xs[1]!.consumeMData | throwError "Expected original predicate"
      let dom := Expr.forallE n ty (.sort .zero) .default
      let k ← consume (ctx.push dom) body tq j (nw+1) next ps
      pure (mkAppN (mkConst ``useWitness us) #[xs[0]!, xs[1]!, target, .lam n ty k .default])
    else if a.getAppFn.isConstOf ``And then
      unless j < 39 do throwError "Unexpected C5 field"
      let dom := Expr.forallE `field xs[0]! (.sort .zero) .default
      let k ← consume (ctx.push dom) (xs[1]!.liftLooseBVars 0 1) tq (j+1) nw next ps
      pure (mkAppN (mkConst ``And.elim [.zero]) #[xs[0]!, xs[1]!, target, .lam `field xs[0]! k .default])
    else
      throwError "Unexpected original C5 suffix {j}/{nw}"
  if (j+nw) % 8 == 0 then
    storeCut ctx a target pr (j+nw) ps
  else pure pr

private partial def rawDirectOuter (t terminalValue cornerValue : Expr)
    (ctx : Array Expr) (full next : Name) (ps : List Name) :
    CoreM (Expr × Expr) := do
  match t.consumeMData with
  | b@(.forallE _ _ body _) | b@(.letE _ _ _ body _) =>
    rawDirectOuter body terminalValue cornerValue (ctx.push b) full next ps
  | t =>
    unless t.isSort do throwError "Expected terminal Prop result"
    let args := arguments ctx
    let terminal := terminalValue.beta args
    let a := cornerValue.beta args
    let goal := Expr.letE `target (.sort .zero) terminal (.sort .zero) false
    let k ← consume (ctx.push goal) (a.liftLooseBVars 0 1) (.bvar 0) 0 0 next ps
    let f := Expr.letE `target (.sort .zero) terminal k false
    let proof := mkApp f (mkAppN (mkConst full (ps.map Level.param)) args)
    return (wrap ctx false terminal, wrap ctx true proof)

run_cmd do
  let terminal :=
    ``BiranII.OriginalPhysicalSelectedFamilyGenericInterpolationUpperStatement.actual_original_physical_selected_family_generic_interpolation_upper_statement
  let corner :=
    ``AuditBiranIIOriginalPhysicalSelectedFamilyFixedGeometricCornerLiteral.literal_original_physical_selected_family_fixed_geometric_corner_statement
  let full :=
    ``AuditBiranIIOriginalPhysicalSelectedFamilyFixedGeometricCornerLiteral.literal_actual_original_physical_selected_family_fixed_geometric_corner
  let next :=
    ``BiranII.PhysicalGenericTerminalLocal.actual_physical_generic_terminal_local_assembly
  let .defnInfo d ← getConstInfo terminal
    | throwError "Expected independently elaborated original terminal proposition"
  let .defnInfo c ← getConstInfo corner
    | throwError "Expected independently checked original C5 proposition"
  let h ← getConstInfo full
  let q ← getConstInfo next
  unless d.levelParams == c.levelParams && c.levelParams == h.levelParams &&
      d.levelParams == q.levelParams do
    throwError "Original C5 / terminal universe telescope changed"
  unless rawForallCount d.type == rawForallCount c.type do
    throwError "Original C5 / terminal outer telescope changed"
  let (actualType,proof) ← liftCoreM <|
    rawDirectOuter d.type d.value c.value #[] full next d.levelParams
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalPhysicalSelectedFamilyGenericInterpolationUpper.actual_original_physical_selected_family_generic_interpolation_upper
    levelParams := d.levelParams
    type := actualType
    value := proof })

end BiranII.PhysicalGenericTerminalDirectChosen
