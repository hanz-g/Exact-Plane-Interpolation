import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarData
import Lean.Elab.Command
import Lean.Util.ReplaceExpr

/-! Specify the four operand equalities using the section theorem and the data aliases. Each
equality is checked separately. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
universe u v

theorem stage11_old_alias_application_eq
    {A : Sort u} {B : Sort v} (f g : A → B) (a b : A)
    (hf : f = g) (ha : a = b) : f a = g b := by
  cases hf
  cases ha
  rfl

def stage11OldAliasPeel : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .forallE _ _ b _ => stage11OldAliasPeel n b
  | _+1, _ => none

def stage11OldAliasClose (lam : Bool) : Nat → Expr → Expr → Option Expr
  | 0, _, e => some e
  | n+1, .forallE nm dom rest bi, e => do
      let r ← stage11OldAliasClose lam n rest e
      if lam then return .lam nm dom r bi
      else return .forallE nm dom r bi
  | _+1, _, _ => none

structure Stage11OldAliasData where
  levelNames : List Name
  us : List Level
  heldTel : Expr
  dataTel : Expr
  resultTy : Expr
  eqLevel : Level
  lArgTy : Expr
  rArgTy : Expr
  lFnTy : Expr
  rFnTy : Expr
  lFnRaw : Expr
  lFnAlias : Expr
  lArgRaw : Expr
  lArgAlias : Expr
  rFnRaw : Expr
  rFnAlias : Expr
  rArgRaw : Expr
  rArgAlias : Expr

private def stage11OldAliasApp (nm : Name) (us : List Level) (args : Array Expr) :
    Lean.Elab.Term.TermElabM Expr := do
  let d ← getConstInfo nm
  unless d.levelParams.length == us.length do throwError "Stage11 alias universe {nm}"
  let some t := stage11OldAliasPeel args.size d.type
    | throwError "Stage11 alias telescope {nm}"
  match t with
  | .forallE _ _ _ _ => throwError "Stage11 unsaturated alias {nm}"
  | _ => pure ()
  return mkAppN (mkConst nm us) args

private def stage11OldAliasDomain (e : Expr) (j : Nat) :
    Lean.Elab.Term.TermElabM Expr := do
  let some t := stage11OldAliasPeel j e | throwError "Stage11 Data binder {j}"
  let .forallE _ d _ _ := t | throwError "Stage11 Data binder domain {j}"
  return d

private def stage11OldAliasFnType (e res : Expr) :
    Lean.Elab.Term.TermElabM (Expr × Expr) := do
  let .const n us := e.getAppFn | throwError "Stage11 actual application is not constant headed"
  let a := e.getAppArgs
  unless a.size > 0 do throwError "Stage11 empty actual application"
  let d ← getConstInfo n
  let k := a.size-1
  let some t := stage11OldAliasPeel k (d.type.instantiateLevelParams d.levelParams us)
    | throwError "Stage11 actual application telescope {n}"
  let .forallE name dom _ bi := t.instantiateRev (a.extract 0 k)
    | throwError "Stage11 actual application domain {n}"
  return (dom, Expr.forallE name dom (res.liftLooseBVars 0 1) bi)

def stage11OldAliasData : Lean.Elab.Term.TermElabM Stage11OldAliasData := do
  let p ← getConstInfo ``original_Coble_actual_W_ambient_native_old_Gamma_generator_scalar
  let us := p.levelParams.map Level.param
  let some body := stage11OldAliasPeel 15 p.type
    | throwError "original held Stage11 old native theorem must have fifteen binders"
  let some (ty,l,r) := body.eq? | throwError "original held actual equality"
  let .const eqName [eqL] := body.getAppFn | throwError "original Eq universe"
  unless eqName == ``Eq do throwError "original conclusion is not Eq"
  unless l.getAppFn.isConstOf ``DFunLike.coe && r.getAppFn.isConstOf ``HSMul.hSMul do
    throwError "not the original native section-map and scalar action"
  let la := l.getAppArgs
  let ra := r.getAppArgs
  unless la.size == 6 && ra.size == 6 do throwError "exact native application counts"
  unless la[5]!.getAppFn.isConstOf ``EPI.ActualNativePullbackSections.actualNativePullSectionLE &&
      ra[5]!.getAppFn.isConstOf ``EPI.ActualNativePullbackSections.actualNativePullSectionLE do
    throwError "exact held actual pulled sections"
  -- The actual old theorem binder order, independently read from its
  -- object, is K, three field instances, A,hV,d,q,U1,U2,T,hu1,hu2,hu3,hT.
  let common := #[Expr.bvar 14,Expr.bvar 13,Expr.bvar 12,Expr.bvar 11]
  let first ← stage11OldAliasApp ``Stage11SignedNative.firstGen us
    (common ++ #[.bvar 10,.bvar 8,.bvar 7,.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 1])
  let old ← stage11OldAliasApp ``Stage11SignedNative.oldGen us
    (common ++ #[.bvar 10,.bvar 9,.bvar 8,.bvar 7,.bvar 4,.bvar 0])
  let ell ← stage11OldAliasApp ``Stage11SignedNative.ell us (common ++ #[.bvar 8,.bvar 4])
  let fi ← getConstInfo ``Stage11SignedNative.fromGamma
  let some _ := stage11OldAliasPeel 6 fi.type | throwError "actual fromGamma alias arity"
  let changed := Expr.replace (fun e =>
    if e.getAppFn.isConstOf ``originalCobleDVRSecondWAmbientIso_from_Gamma &&
        e.getAppNumArgs == 7 then
      let a := e.getAppArgs
      some (mkAppN (mkConst ``Stage11SignedNative.fromGamma us)
        (a.extract 0 4 ++ #[a[5]!,a[6]!]))
    else none) la[4]!
  unless changed != la[4]! do throwError "held actual fromGamma occurrence not found"
  let lraw := mkAppN l.getAppFn (la.extract 0 5)
  let lalias := mkAppN l.getAppFn ((la.extract 0 5).set! 4 changed)
  let rraw := mkAppN r.getAppFn (ra.extract 0 5)
  let ralias := mkAppN r.getAppFn ((ra.extract 0 5).set! 4 ell)
  let (lty,lfty) ← stage11OldAliasFnType l ty
  let (rty,rfty) ← stage11OldAliasFnType r ty
  -- Independent literal Data-domain telescope: take the actual public
  -- alias declaration domains, inserting the unused intervening original
  -- binders by exact de Bruijn lifting, instead of re-elaborating schemes.
  let fg ← getConstInfo ``Stage11SignedNative.firstGen
  let og ← getConstInfo ``Stage11SignedNative.oldGen
  let ft := fg.type.instantiateLevelParams fg.levelParams us
  let ot := og.type.instantiateLevelParams og.levelParams us
  let mut tel := p.type
  let mut names : Array Name := #[]
  let mut bis : Array BinderInfo := #[]
  let mut ds : Array Expr := #[]
  for j in List.range 15 do
    let .forallE bn dom rest bi := tel | throwError "held original binder {j}"
    let newDom : Expr ←
      if j == 4 then stage11OldAliasDomain ft 4
      else if j == 5 then stage11OldAliasDomain ot 5
      else if 6 ≤ j ∧ j ≤ 13 then do
        let dom₁ : Expr ← stage11OldAliasDomain ft (j-1)
        pure (dom₁.liftLooseBVars (j-6) 1)
      else if j == 14 then do
        let dom₂ : Expr ← stage11OldAliasDomain ot 9
        pure ((dom₂.liftLooseBVars 1 2).liftLooseBVars 0 3)
      else pure dom
    names := names.push bn
    bis := bis.push bi
    ds := ds.push newDom
    tel := rest
  let mut dt := body
  for j in (List.range 15).reverse do
    dt := .forallE names[j]! ds[j]! dt bis[j]!
  return {
    levelNames := p.levelParams, us := us, heldTel := p.type, dataTel := dt,
    resultTy := ty, eqLevel := eqL, lArgTy := lty, rArgTy := rty,
    lFnTy := lfty, rFnTy := rfty, lFnRaw := lraw, lFnAlias := lalias,
    lArgRaw := la[5]!, lArgAlias := first, rFnRaw := rraw, rFnAlias := ralias,
    rArgRaw := ra[5]!, rArgAlias := old
  }

structure Stage11OldAliasLeafSpec where
  name : Name
  levelNames : List Name
  type : Expr
  value : Expr

def stage11OldAliasLeafSpec (j : Nat) :
    Lean.Elab.Term.TermElabM Stage11OldAliasLeafSpec := do
  let D ← stage11OldAliasData
  let (a,b,ty,s) ←
    if j == 0 then pure (D.lFnAlias,D.lFnRaw,D.lFnTy,"left_function")
    else if j == 1 then pure (D.lArgAlias,D.lArgRaw,D.lArgTy,"first_generator")
    else if j == 2 then pure (D.rFnAlias,D.rFnRaw,D.rFnTy,"right_function")
    else if j == 3 then pure (D.rArgAlias,D.rArgRaw,D.rArgTy,"old_generator")
    else throwError "Stage11 old alias leaf index"
  let prop := mkApp3 (mkConst ``Eq [D.eqLevel]) ty a b
  let proof := mkApp2 (mkConst ``Eq.refl [D.eqLevel]) ty a
  let some t := stage11OldAliasClose false 15 D.heldTel prop
    | throwError "exact Stage11 old alias operand equality telescope"
  let some v := stage11OldAliasClose true 15 D.heldTel proof
    | throwError "exact Stage11 old alias operand equality proof telescope"
  return {
    name := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative ("actual_stage11_old_alias_" ++ s ++ "_eq"),
    levelNames := D.levelNames, type := t, value := v
  }

def admitStage11OldAliasLeaf (j : Nat) : Lean.Elab.Term.TermElabM Unit := do
  let d ← stage11OldAliasLeafSpec j
  Lean.addDecl (.thmDecl {name := d.name,levelParams := d.levelNames,type := d.type,value := d.value})

def auditStage11OldAliasLeaf (j : Nat) : Lean.Elab.Term.TermElabM Unit := do
  let d ← stage11OldAliasLeafSpec j
  let c ← getConstInfo d.name
  unless c.type == d.type && c.levelParams == d.levelNames do
    throwError "Stage11 actual alias leaf wrong exact type"
  Lean.addDecl (.thmDecl {
    name := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization.LiteralSignedScalar ("literal_" ++ d.name.getString!),
    levelParams := d.levelNames,type := d.type,value := mkConst d.name (d.levelNames.map Level.param)
  })

run_cmd
  liftTermElabM do
    discard <| stage11OldAliasData
    for j in List.range 4 do
      discard <| stage11OldAliasLeafSpec j

end EPIPaperISexticProj.E0AlgebraicSpecialization
