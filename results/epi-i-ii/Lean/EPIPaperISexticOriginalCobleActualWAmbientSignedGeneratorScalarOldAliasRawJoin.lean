import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarOldAliasLeftFunction
import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarOldAliasFirstGenerator
import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarOldAliasRightFunction
import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarOldAliasOldGenerator
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

def stage11OldAliasExactType (dataDomains : Bool) :
    Lean.Elab.Term.TermElabM Expr := do
  let D ← stage11OldAliasData
  let prop := mkApp3 (mkConst ``Eq [D.eqLevel]) D.resultTy
    (.app D.lFnAlias D.lArgAlias) (.app D.rFnAlias D.rArgAlias)
  let some t := stage11OldAliasClose false 15
      (if dataDomains then D.dataTel else D.heldTel) prop
    | throwError "actual Stage11 original alias statement telescope"
  return t

run_cmd
  liftTermElabM do
    let D ← stage11OldAliasData
    let args := ((List.range 15).reverse.map Expr.bvar).toArray
    let mut proof : Array Expr := #[]
    for j in List.range 4 do
      let d ← stage11OldAliasLeafSpec j
      let c ← getConstInfo d.name
      unless c.type == d.type && c.levelParams == d.levelNames do
        throwError "wrong checked Stage11 actual alias equality {d.name}"
      proof := proof.push (mkAppN (mkConst d.name D.us) args)
    let lA := Expr.app D.lFnAlias D.lArgAlias
    let lR := Expr.app D.lFnRaw D.lArgRaw
    let rA := Expr.app D.rFnAlias D.rArgAlias
    let rR := Expr.app D.rFnRaw D.rArgRaw
    let hL := mkAppN (mkConst ``stage11_old_alias_application_eq [D.eqLevel,D.eqLevel])
      #[D.lArgTy,D.resultTy,D.lFnAlias,D.lFnRaw,D.lArgAlias,D.lArgRaw,proof[0]!,proof[1]!]
    let hR := mkAppN (mkConst ``stage11_old_alias_application_eq [D.eqLevel,D.eqLevel])
      #[D.rArgTy,D.resultTy,D.rFnAlias,D.rFnRaw,D.rArgAlias,D.rArgRaw,proof[2]!,proof[3]!]
    let hOld := mkAppN (mkConst ``original_Coble_actual_W_ambient_native_old_Gamma_generator_scalar D.us) args
    let h₁ := mkAppN (mkConst ``Eq.trans [D.eqLevel]) #[D.resultTy,lA,lR,rR,hL,hOld]
    let h₂ := mkAppN (mkConst ``Eq.symm [D.eqLevel]) #[D.resultTy,rA,rR,hR]
    let h := mkAppN (mkConst ``Eq.trans [D.eqLevel]) #[D.resultTy,lA,rR,rA,h₁,h₂]
    let t ← stage11OldAliasExactType false
    let some v := stage11OldAliasClose true 15 D.heldTel h
      | throwError "actual Stage11 old alias proof telescope"
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.Stage11SignedNative.actual_stage11_old_generator_value_on_held_domain,
      levelParams := D.levelNames,type := t,value := v })

end EPIPaperISexticProj.E0AlgebraicSpecialization
