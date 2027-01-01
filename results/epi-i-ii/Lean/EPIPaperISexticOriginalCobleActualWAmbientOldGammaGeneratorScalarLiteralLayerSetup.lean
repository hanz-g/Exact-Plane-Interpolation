import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalarLiteralOperandSetup

/-! Split the literal section equality at the actual native application spine. Every function
and source section is checked separately on the held 15-binder domain. This setup merely
extracts the checked actual operands; the only theorem here is generic congruence. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
universe u v
theorem stage10_literal_actual_application_eq
    {A : Sort u} {B : Sort v} (f g : A → B) (a b : A)
    (hf : f = g) (ha : a = b) : f a = g b := by
  cases hf
  cases ha
  rfl

structure Stage10LiteralApplicationLayer where
  fnA : Expr
  fnB : Expr
  argA : Expr
  argB : Expr
  argTy : Expr
  resultTy : Expr
  fnTy : Expr

structure Stage10LiteralApplicationData where
  D : Stage10LiteralOperandData
  layers : Array Stage10LiteralApplicationLayer
  baseA : Expr
  baseB : Expr
  baseTy : Expr

private def stage10LiteralSplitApplication (a b ty : Expr) :
    Lean.Elab.Term.TermElabM Stage10LiteralApplicationLayer := do
  let .const n us := a.getAppFn | throwError "expected actual constant-headed native application"
  let .const n' _ := b.getAppFn | throwError "expected independently elaborated literal application"
  unless n == n' do throwError "different native application heads {n}, {n'}"
  let aa := a.getAppArgs
  let ba := b.getAppArgs
  unless aa.size == ba.size && aa.size > 0 do
    throwError "different actual native application argument counts"
  let k := aa.size-1
  let ap := aa.extract 0 k
  let bp := ba.extract 0 k
  let c ← getConstInfo n
  let some t := stage10LiteralPeelForall k (c.type.instantiateLevelParams c.levelParams us)
    | throwError "wrong native application constant telescope: {n}"
  let .forallE bn dom _ bi := t.instantiateRev ap
    | throwError "native application source domain is not Pi: {n}"
  -- The actual maps of native section modules are nondependent in the
  -- final section argument, with the result type already checked by
  -- the containing expression. The subsequent kernel verifies this.
  let ft := Expr.forallE bn dom (ty.liftLooseBVars 0 1) bi
  return {
    fnA := mkAppN a.getAppFn ap, fnB := mkAppN b.getAppFn bp,
    argA := aa[k]!, argB := ba[k]!,argTy := dom,resultTy := ty,fnTy := ft
  }

def stage10LiteralApplicationData (isRight : Bool) :
    Lean.Elab.Term.TermElabM Stage10LiteralApplicationData := do
  let D ← stage10LiteralOperandData
  let mut a := if isRight then D.mainRight else D.mainLeft
  let mut b := if isRight then D.literalRight else D.literalLeft
  let mut ty := D.mainTy
  let mut layers : Array Stage10LiteralApplicationLayer := #[]
  let n := if isRight then 3 else 4
  for j in List.range n do
    let .const nm _ := a.getAppFn | throwError "nonconstant actual application in literal spine"
    if j > 0 then
      unless nm == ``EPI.ActualNativePullbackSections.actualNativePullSectionLE do
        throwError "unexpected exact native section pullback head at layer {j}: {nm}"
    let layer ← stage10LiteralSplitApplication a b ty
    layers := layers.push layer
    a := layer.argA
    b := layer.argB
    ty := layer.argTy
  let expected := if isRight then ``originalCobleActualGammaAOldProductGeneratorSection
    else ``originalCobleActualGammaAFirstProductGeneratorSection
  unless a.getAppFn.isConstOf expected do
    throwError "not the exact expected actual original ambient generator {expected}; actual {a.getAppFn}"
  unless b.getAppFn.isConstOf ``EPI.ActualOpenModuleFrame.ambientCompatibleFrameSection do
    throwError "not the independent literal ambient frame generator"
  return {D := D, layers := layers, baseA := a, baseB := b, baseTy := ty}

def stage10LiteralApplicationLeafSpec (isRight : Bool) (j : Nat) :
    Lean.Elab.Term.TermElabM Stage10LiteralLeafSpec := do
  let E ← stage10LiteralApplicationData isRight
  let D := E.D
  let base := j == E.layers.size
  let (ty,a,b) ← if base then pure (E.baseTy,E.baseA,E.baseB) else do
    let some L := E.layers[j]? | throwError "literal application layer index out of bounds"
    pure (L.fnTy,L.fnA,L.fnB)
  let suffix := if isRight then "right_" else "left_"
  let leaf := if base then "actual_stage10_literal_" ++ suffix ++ "base_generator_eq"
    else "actual_stage10_literal_" ++ suffix ++ "function_" ++ toString j ++ "_eq"
  let prop := mkApp3 (mkConst ``Eq [D.eqLevel]) ty a b
  let proof := mkApp2 (mkConst ``Eq.refl [D.eqLevel]) ty a
  let some t := stage10LiteralClose false 15 D.mainTel prop
    | throwError "literal application leaf equality telescope"
  let some v := stage10LiteralClose true 15 D.mainTel proof
    | throwError "literal application leaf proof telescope"
  return {
    name := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization leaf,
    levelNames := D.levelNames,type := t,value := v
  }

def admitStage10LiteralApplicationLeaf (isRight : Bool) (j : Nat) :
    Lean.Elab.Term.TermElabM Unit := do
  let d ← stage10LiteralApplicationLeafSpec isRight j
  Lean.addDecl (.thmDecl {
    name := d.name,levelParams := d.levelNames,type := d.type,value := d.value
  })

def auditStage10LiteralApplicationLeaf (isRight : Bool) (j : Nat) :
    Lean.Elab.Term.TermElabM Unit := do
  let d ← stage10LiteralApplicationLeafSpec isRight j
  let i ← getConstInfo d.name
  unless i.type == d.type && i.levelParams == d.levelNames do
    throwError "wrong independent actual literal native application equality"
  Lean.addDecl (.thmDecl {
    name := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization ("literal_" ++ d.name.getString!),
    levelParams := d.levelNames,type := d.type,value := mkConst d.name (d.levelNames.map Level.param)
  })

run_cmd
  liftTermElabM do
    for b in [false,true] do
      let E ← stage10LiteralApplicationData b
      for j in List.range (E.layers.size+1) do
        discard <| stage10LiteralApplicationLeafSpec b j

end EPIPaperISexticProj.E0AlgebraicSpecialization
