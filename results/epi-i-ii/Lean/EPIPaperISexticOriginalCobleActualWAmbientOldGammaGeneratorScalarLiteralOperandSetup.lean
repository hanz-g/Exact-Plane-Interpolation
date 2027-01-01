import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalarLiteralLeft
import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalarLiteralRight
import Lean.Elab.Command

/-! Inspect the independently elaborated literal native operands against
the exact held main theorem. No whole-telescope definitional comparison
is attempted in this setup; the two actual operands are checked later. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

def stage10LiteralPeelLam : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .lam _ _ b _ => stage10LiteralPeelLam n b
  | _+1, _ => none

def stage10LiteralPeelForall : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .forallE _ _ b _ => stage10LiteralPeelForall n b
  | _+1, _ => none

def stage10LiteralClose (isLam : Bool) : Nat → Expr → Expr → Option Expr
  | 0, _, body => some body
  | n+1, .forallE name dom rest bi, body => do
      let r ← stage10LiteralClose isLam n rest body
      if isLam then return .lam name dom r bi
      else return .forallE name dom r bi
  | _+1, _, _ => none

structure Stage10LiteralOperandData where
  levelNames : List Name
  us : List Level
  mainTel : Expr
  literalTel : Expr
  literalRightTel : Expr
  mainTy : Expr
  literalLeftTy : Expr
  literalRightTy : Expr
  eqLevel : Level
  mainLeft : Expr
  mainRight : Expr
  literalLeft : Expr
  literalRight : Expr

def stage10LiteralOperandData : Lean.Elab.Term.TermElabM Stage10LiteralOperandData := do
  let p ← getConstInfo ``original_Coble_actual_W_ambient_native_old_Gamma_generator_scalar
  let .defnInfo l ← getConstInfo ``Stage10LiteralScope.Left
    | throwError "independent original left operand not checked definition"
  let .defnInfo r ← getConstInfo ``Stage10LiteralScope.Right
    | throwError "independent original right operand not checked definition"
  let us := p.levelParams.map Level.param
  unless l.levelParams.length == us.length && r.levelParams.length == us.length do
    throwError "original literal ambient operand universe mismatch"
  let mt := p.type
  let lt := l.type.instantiateLevelParams l.levelParams us
  let rt := r.type.instantiateLevelParams r.levelParams us
  let some me := stage10LiteralPeelForall 15 mt
    | throwError "held main original 15-binder telescope"
  let some (ty,a,b) := me.eq? | throwError "held main actual section equality"
  let .const eqName [eqL] := me.getAppFn | throwError "held main Eq universe"
  unless eqName == ``Eq do throwError "held main conclusion not Eq"
  let some la := stage10LiteralPeelLam 15 (l.value.instantiateLevelParams l.levelParams us)
    | throwError "literal left exact 15 binders"
  let some rb := stage10LiteralPeelLam 15 (r.value.instantiateLevelParams r.levelParams us)
    | throwError "literal right exact 15 binders"
  let some lty := stage10LiteralPeelForall 15 lt
    | throwError "literal left result type"
  let some rty := stage10LiteralPeelForall 15 rt
    | throwError "literal right result type"
  return {
    levelNames := p.levelParams, us := us, mainTel := mt, literalTel := lt,
    literalRightTel := rt, mainTy := ty, literalLeftTy := lty, literalRightTy := rty,
    eqLevel := eqL, mainLeft := a, mainRight := b, literalLeft := la, literalRight := rb
  }

structure Stage10LiteralLeafSpec where
  name : Name
  levelNames : List Name
  type : Expr
  value : Expr

def stage10LiteralOperandSpec (isRight : Bool) :
    Lean.Elab.Term.TermElabM Stage10LiteralLeafSpec := do
  let D ← stage10LiteralOperandData
  let (a,b,leaf) := if isRight then
      (D.mainRight,D.literalRight,"actual_stage10_literal_right_operand_eq")
    else (D.mainLeft,D.literalLeft,"actual_stage10_literal_left_operand_eq")
  let prop := mkApp3 (mkConst ``Eq [D.eqLevel]) D.mainTy a b
  let proof := mkApp2 (mkConst ``Eq.refl [D.eqLevel]) D.mainTy a
  let some t := stage10LiteralClose false 15 D.mainTel prop
    | throwError "original literal operand equality telescope"
  let some v := stage10LiteralClose true 15 D.mainTel proof
    | throwError "original literal operand proof telescope"
  return {
    name := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization leaf,
    levelNames := D.levelNames, type := t, value := v
  }

def admitStage10LiteralOperand (isRight : Bool) : Lean.Elab.Term.TermElabM Unit := do
  let d ← stage10LiteralOperandSpec isRight
  Lean.addDecl (.thmDecl {
    name := d.name, levelParams := d.levelNames, type := d.type, value := d.value
  })

def auditStage10LiteralOperand (isRight : Bool) : Lean.Elab.Term.TermElabM Unit := do
  let d ← stage10LiteralOperandSpec isRight
  let i ← getConstInfo d.name
  unless i.type == d.type && i.levelParams == d.levelNames do
    throwError "wrong original literal section operand equality"
  Lean.addDecl (.thmDecl {
    name := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization ("literal_" ++ d.name.getString!),
    levelParams := d.levelNames, type := d.type,
    value := mkConst d.name (d.levelNames.map Level.param)
  })

run_cmd
  liftTermElabM do
    let d ← stage10LiteralOperandData
    let mut mt := d.mainTel
    let mut lt := d.literalTel
    let mut rt := d.literalRightTel
    for _ in List.range 15 do
      let .forallE _ _ mb _ := mt | throwError "held main binder unavailable"
      let .forallE _ _ lb _ := lt | throwError "literal left binder unavailable"
      let .forallE _ _ rb _ := rt | throwError "literal right binder unavailable"
      mt := mb
      lt := lb
      rt := rb
    let _ ← stage10LiteralOperandSpec false
    let _ ← stage10LiteralOperandSpec true
    pure ()

end EPIPaperISexticProj.E0AlgebraicSpecialization
