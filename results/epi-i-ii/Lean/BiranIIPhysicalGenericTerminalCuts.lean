import BiranIIOriginalPhysicalSelectedFamilyGenericInterpolationUpperStatement
import Lean.Elab.Command
import Lean.Elab.Term
import Lean.Meta.AppBuilder

/-! Construct the intermediate implications from the full family statement to Terminal3. The
metaprogram supplies no geometric assumptions. -/
namespace BiranII.PhysicalGenericTerminalCuts
open Lean Lean.Meta Lean.Elab Lean.Elab.Term
set_option autoImplicit false

def terminalSchema : Name :=
  ``BiranII.OriginalPhysicalSelectedFamilyGenericInterpolationUpperStatement.actual_original_physical_selected_family_generic_interpolation_upper_statement

def cornerSchema : Name :=
  ``AuditBiranIIOriginalPhysicalSelectedFamilyFixedGeometricCornerLiteral.literal_original_physical_selected_family_fixed_geometric_corner_statement

private def terminalLets : Array Name :=
  #[`terminalFiniteMarks,`terminalFintypeMarks,`terminalFOwn,`terminalHWeight,
    `terminalInfK,`terminalSVOld,`terminalUold,`terminalJstrOld,`terminalToYOld,
    `terminalOverOld,`terminalHOld,`β₀,`γ₀,`c₀,`Kη,`aη,`Yη]

private def cornerFields : Array Name :=
  #[`hCount,`hInj,`hNon,`hMotion,`hCodim,`hNums,`hBest,
    `hProper,`hEt,`hRead,`hEtCommon,`hRegT,`hβr,`hr,`hM,`hAxes,`he,`hGoodD,`hδ,
    `hCover,`hOverlap,`hEach,`hEtBase,`hPointE,`hGood,
    `hα,`hPoint,`hOpen,`hFlat,`hGproper,`hFproper,`hGflat,`hTflat,`hrZ,
    `hvE,`hInt,`hGeom,`hGamma,`hLocal]

private def cornerWitnessName (n : Name) : Name :=
  match n.eraseMacroScopes with
  | `hFin => `hFinOld
  | `_hForeign => `hForeign
  | `_hED => `hED
  | m => m

private def cornerLetName (n : Name) (j : Nat) : Name :=
  if j ≥ 37 && n.eraseMacroScopes == `β then `βActual
  else if j ≥ 38 && n.eraseMacroScopes == `γ then `γActual
  else n.eraseMacroScopes

private partial def withTerminalLets (t : Expr) (xs : Array Expr) (i : Nat)
    (k : Expr → Array Expr → TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) := do
  match t.consumeMData with
  | .letE _ ty val body _ =>
    unless i < terminalLets.size do throwError "Unexpected terminal let prefix"
    withLetDecl terminalLets[i]! ty val fun x =>
      withTerminalLets (body.instantiate1 x) (xs.push x) (i+1) k
  | t =>
    unless i == terminalLets.size do throwError "Terminal original let prefix changed: {i}"
    k t xs

private partial def withCornerCut (a t : Expr) (xs args : Array Expr) (j nw cutJ cutW : Nat)
    (k : Array Expr → Array Expr → Expr → Expr → TermElabM (Expr × Expr)) :
    TermElabM (Expr × Expr) := do
  if j == cutJ && nw == cutW then return ← k xs args a t
  match a.consumeMData with
  | .letE n ty val body _ =>
    withLetDecl (cornerLetName n j) ty val fun x =>
      withCornerCut (body.instantiate1 x) t (xs.push x) args j nw cutJ cutW k
  | a =>
    if a.getAppFn.isConstOf ``Exists then
      unless nw < 25 do throwError "Unexpected original physical existential {j}/{nw}"
      let aa := a.getAppArgs
      let .lam n ty body _ := aa[1]!.consumeMData
        | throwError "Expected original C5 witness"
      withLocalDeclD (cornerWitnessName n) ty fun x =>
        withCornerCut (body.instantiate1 x) t (xs.push x) (args.push x)
          j (nw+1) cutJ cutW k
    else if a.getAppFn.isConstOf ``And then
      unless j < cornerFields.size do throwError "Unexpected original C5 field {j}/{nw}"
      let aa := a.getAppArgs
      withLocalDeclD cornerFields[j]! aa[0]! fun x =>
        withCornerCut aa[1]! t (xs.push x) (args.push x) (j+1) nw cutJ cutW k
    else throwError "Unexpected original C5 cut {j}/{nw}"

def withExactTerminalCut (cutJ cutW : Nat)
    (k : Array Expr → Array Expr → Expr → Expr → TermElabM (Expr × Expr)) :
    TermElabM (Expr × Expr) := do
  let .defnInfo d ← getConstInfo terminalSchema
    | throwError "Expected original independently elaborated terminal proposition"
  let .defnInfo c ← getConstInfo cornerSchema
    | throwError "Expected fully checked original physical corner schema"
  unless d.levelParams == c.levelParams do
    throwError "Original C5 and terminal universe telescope changed"
  let n ← forallTelescope c.type fun ys _ => pure ys.size
  forallTelescope d.type fun outer _ => do
    unless outer.size == n do throwError "Original C5 and terminal outer telescope changed"
    withTerminalLets (d.value.beta outer) outer 0 fun t xs =>
      withCornerCut (c.value.beta outer) t xs outer 0 0 cutJ cutW k

private partial def eliminateUntil (a t p : Expr) (args : Array Expr)
    (j nw stopJ stopW : Nat) (next : Name) : MetaM Expr := do
  if j == stopJ && nw == stopW then
    let h ← getConstInfo next
    return mkAppN (mkConst next (h.levelParams.map Level.param)) (args.push p)
  match a.consumeMData with
  | .letE n ty val body _ =>
    withLetDecl (cornerLetName n j) ty val fun x => do
      let out ← eliminateUntil (body.instantiate1 x) t p args j nw stopJ stopW next
      mkLambdaFVars #[x] out (generalizeNondepLet := false)
  | a =>
    if a.getAppFn.isConstOf ``Exists then
      unless nw < 25 do throwError "Unexpected original C5 elimination witness"
      let aa := a.getAppArgs
      let .lam n ty body _ := aa[1]!.consumeMData
        | throwError "Expected original C5 existential"
      withLocalDeclD (cornerWitnessName n) ty fun x =>
        withLocalDeclD `actualCornerWitnessProof (body.instantiate1 x) fun hx => do
          let out ← eliminateUntil (body.instantiate1 x) t hx (args.push x)
            j (nw+1) stopJ stopW next
          let branch ← mkLambdaFVars #[x,hx] out
          pure (mkAppN (mkConst ``Exists.elim [← getLevel ty]) #[aa[0]!,aa[1]!,t,p,branch])
    else if a.getAppFn.isConstOf ``And then
      unless j < cornerFields.size do throwError "Unexpected original C5 elimination field"
      let aa := a.getAppArgs
      let l := mkAppN (mkConst ``And.left) #[aa[0]!,aa[1]!,p]
      let r := mkAppN (mkConst ``And.right) #[aa[0]!,aa[1]!,p]
      withLetDecl cornerFields[j]! aa[0]! l fun hl =>
        withLetDecl `actualCornerRemainingProof aa[1]! r fun hr => do
          let out ← eliminateUntil aa[1]! t hr (args.push hl) (j+1) nw stopJ stopW next
          mkLambdaFVars #[hl,hr] out (generalizeNondepLet := false)
    else throwError "Unexpected original C5 elimination terminal {j}/{nw}"

def proveTerminalCut (cutJ cutW stopJ stopW : Nat) (next : Name) :
    TermElabM (Expr × Expr) :=
  withExactTerminalCut cutJ cutW fun xs args a t =>
    withLocalDeclD `actualCornerRemainingProof a fun p => do
      let out ← eliminateUntil a t p args cutJ cutW stopJ stopW next
      let resultType ← mkForallFVars (xs.push p) t (generalizeNondepLet := false)
      let proof ← mkLambdaFVars (xs.push p) out (generalizeNondepLet := false)
      pure (resultType,proof)

def proveTerminalFromActualFullCorner (firstCut : Name) : TermElabM (Expr × Expr) := do
  let .defnInfo d ← getConstInfo terminalSchema
    | throwError "Expected exact full original terminal statement"
  let h ← getConstInfo ``BiranII.OriginalPhysicalSelectedFamilyFixedGeometricCorner.actual_original_physical_selected_family_fixed_geometric_corner
  let c ← getConstInfo firstCut
  forallTelescope d.type fun xs _ => do
    let resultType ← mkForallFVars xs (d.value.beta xs)
    let cornerProof := mkAppN (mkConst h.name (h.levelParams.map Level.param)) xs
    let out := mkAppN (mkConst firstCut (c.levelParams.map Level.param)) (xs.push cornerProof)
    let proof ← mkLambdaFVars xs out
    pure (resultType,proof)

end BiranII.PhysicalGenericTerminalCuts
