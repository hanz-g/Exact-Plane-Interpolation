import BiranIIOriginalSecondPhysicalVerticalHorizontalAtlasTransport
import BiranIIOriginalSecondPhysicalVerticalHorizontalMarkedRegular
import Lean.Elab.Command
import Lean.Meta.InferType

/-! Assemble the actual B_i horizontal atlas out of two previously
checked original theorems. Their elaborated telescopes are reused
verbatim (not re-elaborated through their large dependent aliases).
The emitted declaration is checked by the ordinary Lean kernel. -/
namespace BiranII.OriginalSecondPhysicalVerticalHorizontalRegularAtlas
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

private def atlasHead : Name :=
  ``BiranII.OriginalSecondPhysicalVerticalHorizontalAtlasTransport.actual_original_vertical_horizontal_atlas_transport

private def markedHead : Name :=
  ``BiranII.OriginalSecondPhysicalVerticalHorizontalMarkedRegular.actual_original_second_physical_vertical_horizontal_marked_regular

private partial def storedTail (e : Expr) (args : Array Expr) (idx : Nat := 0) : MetaM Expr :=
  match e with
  | .forallE _ _ body _ =>
    if idx < args.size then storedTail (body.instantiate1 args[idx]!) args (idx + 1)
    else pure e
  | .letE n _ val body _ => do
    let repl := ((← getLCtx).findFromUserName? n).map fun d => Expr.fvar d.fvarId
    storedTail (body.instantiate1 (repl.getD val)) args idx
  | _ => if idx == args.size then pure e else throwError "Stored actual theorem prefix mismatch"

private def existsData (p : Expr) : MetaM (Expr × Expr) := do
  unless p.isAppOfArity ``Exists 2 do
    throwError "Expected a named actual existential"
  let as := p.getAppArgs
  pure (as[0]!,as[1]!)

private def elimCheckedExists
    (hx eqp result : Expr) (nW nH : Name) (k : Expr → Expr → MetaM Expr) : MetaM Expr := do
  let (ty,pred) ← existsData eqp
  withLocalDeclD nW ty fun w => do
    withLocalDeclD nH (pred.beta #[w]) fun h => do
      let t ← k w h
      let funProof ← mkLambdaFVars #[w,h] t
      let u ← getLevel ty
      pure (mkApp5 (mkConst ``Exists.elim [u]) ty pred result hx funProof)

private def graphFromMarkedTail (tail : Expr) : MetaM Expr := do
  let .forallE n aty rest bi := tail | throwError "Expected actual marked index"
  unless n == `a do throwError "Wrong actual mark binder"
  withLocalDecl n bi aty fun a => do
    let .forallE nHi tyHi restHi biHi := rest.instantiate1 a | throwError "Missing actual irrelevant bound"
    withLocalDecl nHi biHi tyHi fun hi => do
      let .forallE nL tyL restL biL := restHi.instantiate1 hi | throwError "Missing actual Proj mark"
      withLocalDecl nL biL tyL fun l => do
        let .forallE nLl tyLl restLl biLl := restL.instantiate1 l | throwError "Missing actual chart equation"
        withLocalDecl nLl biLl tyLl fun hl => do
          let .forallE nφ tyφ restφ biφ := restLl.instantiate1 hl | throwError "Missing actual graph coefficient"
          unless nφ == `φ do throwError "Wrong graph coefficient binder"
          withLocalDecl nφ biφ tyφ fun phi => do
            let .forallE nGraph tyGraph _ _ := restφ.instantiate1 phi | throwError "Missing actual graph ideal equation"
            unless nGraph == `_hGraph do throwError "Wrong graph ideal binder"
            let u ← getLevel tyφ
            let pred ← mkLambdaFVars #[phi] tyGraph
            let g := mkApp2 (mkConst ``Exists [u]) tyφ pred
            for d in #[hi,l,hl] do
              if g.containsFVar d.fvarId! then
                throwError "Selected graph coefficient unexpectedly depends on the atlas witness"
            mkForallFVars #[a] g

private def assembleTail (atlasInfo markedInfo : ConstantInfo) (tail : Expr)
    (args : Array Expr) (nPre : Nat) : MetaM (Expr × Expr) := do
  let some dir := (← getLCtx).findFromUserName? `dir | throwError "No original roster directions"
  let markedArgs := (args.extract 0 nPre).push (.fvar dir.fvarId) ++ args.extract nPre (args.size - 2)
  let markedTail ← storedTail markedInfo.type markedArgs
  let hGraphTy ← graphFromMarkedTail markedTail
  let atlasTerm := mkAppN (mkConst atlasInfo.name (atlasInfo.levelParams.map Level.param)) args
  let markedTerm := mkAppN (mkConst markedInfo.name (markedInfo.levelParams.map Level.param)) markedArgs
  let (_, hPred) ← existsData tail
  let .lam _ hiTy second _ := hPred | throwError "Missing atlas irrelevant predicate"
  let final ← withLocalDeclD `probeHi hiTy fun hi => do
    let (_, lPred) ← existsData (second.instantiate1 hi)
    let .lam _ lTy p2 _ := lPred | throwError "Missing selected atlas family predicate"
    withLocalDeclD `probeL lTy fun l => do
      let pair := p2.instantiate1 l
      unless pair.isAppOfArity ``And 2 do throwError "No actual atlas projection/transfer pair"
      let t := pair.getAppArgs[1]!
      let .forallE _ _ out _ := t | throwError "No actual atlas transfer"
      unless !out.hasLooseBVars do throwError "Atlas output must be independent of its proof"
      pure out
  unless !final.hasLooseBVars do throwError "Leaking local atlas witness"
  withLocalDeclD `_hGraph hGraphTy fun hGraph => do
    let proof ← elimCheckedExists atlasTerm tail final `hi `atlasL fun hi atlasL => do
      let secondTy := hPred.beta #[hi]
      elimCheckedExists atlasL secondTy final `ell `atlasPair fun l pair => do
        let (_, lPred) ← existsData secondTy
        let p := lPred.beta #[l]
        unless p.isAppOfArity ``And 2 do throwError "No actual projection and transport data"
        let hChart := p.getAppArgs[0]!
        let hTransfer := p.getAppArgs[1]!
        let chart := mkApp3 (mkConst ``And.left) hChart hTransfer pair
        let transport := mkApp3 (mkConst ``And.right) hChart hTransfer pair
        let .forallE _ hEach _ _ := hTransfer | throwError "No actual chart regularity premise"
        let .forallE n aTy out bi := hEach | throwError "No actual label-indexed transport"
        let proofEach ← withLocalDecl n bi aTy fun a => do
          let gTy := hGraphTy.bindingBody!.instantiate1 a
          let thisOut := out.instantiate1 a
          let proof ← elimCheckedExists (mkApp hGraph a) gTy thisOut `phi `actualGraph fun phi he => do
            pure (mkAppN markedTerm #[a,mkApp hi a,mkApp l a,mkApp chart a,phi,he])
          mkLambdaFVars #[a] proof
        pure (mkApp transport proofEach)
    return (← mkForallFVars #[hGraph] final, ← mkLambdaFVars #[hGraph] proof)

private partial def assemble (atlasInfo markedInfo : ConstantInfo) (ty : Expr)
    (args : Array Expr) (nPre : Option Nat) : MetaM (Expr × Expr) := do
  match ty with
  | .forallE n t body bi =>
    if n == `V && nPre.isNone then
      let .forallE dn dt _ dbi ← storedTail markedInfo.type args | throwError "Missing actual roster directions"
      unless dn == `dir do throwError "Unexpected boundary of original shared prefix"
      withLocalDecl dn dbi dt fun d => do
        let (type,proof) ← assemble atlasInfo markedInfo ty args (some args.size)
        return (← mkForallFVars #[d] type, ← mkLambdaFVars #[d] proof)
    else
      withLocalDecl n bi t fun x => do
        let (type,proof) ← assemble atlasInfo markedInfo (body.instantiate1 x) (args.push x) nPre
        return (← mkForallFVars #[x] type, ← mkLambdaFVars #[x] proof)
  | .letE n t v body dep =>
    withLetDecl n t v (fun x => do
      let (type,proof) ← assemble atlasInfo markedInfo (body.instantiate1 x) args nPre
      return (.letE n t v (type.abstract #[x]) dep, .letE n t v (proof.abstract #[x]) dep)) dep
  | _ =>
    let some count := nPre | throwError "No original affine atlas boundary"
    assembleTail atlasInfo markedInfo ty args count

run_cmd do
  let a ← getConstInfo atlasHead
  let m ← getConstInfo markedHead
  unless m.levelParams.all (fun l => a.levelParams.contains l) do
    throwError "Actual provider universes are not aligned"
  let (type,value) ← liftTermElabM (assemble a m a.type #[] none)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondPhysicalVerticalHorizontalRegularAtlas.actual_original_second_physical_vertical_horizontal_regular_atlas
    levelParams := a.levelParams
    type := type
    value := value })

end BiranII.OriginalSecondPhysicalVerticalHorizontalRegularAtlas
