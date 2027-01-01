import EPIPaperISexticOriginalCobleActualManuscriptRankPairRepresentativeReadbackEquality

/-! The original exact representative pair theorem from the checked two actual Scope
propositions. Kernel composition only: use the SAME hPair on SAME m,f, with the checked
representative-to-readback equality. This step requires no global vanishing hypothesis for the
pair. -/
open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

def actualNamedRankPairFinalSpec :
    Lean.Elab.Term.TermElabM (List Name × Expr × Expr) := do
  let D ← actualNamedRankPairOperandData
  let args12 := (List.range 12).reverse.toArray.map mkBVar
  let pair := mkAppN (mkConst ``CobleNamedRankScope.PairCondition D.us) args12
  let rep := mkAppN (mkConst ``CobleNamedRankScope.RepresentativePairCondition D.us) args12
  let typeBody := Expr.forallE `hPair pair (rep.liftLooseBVars 0 1) .default
  let .forallE mn mt r mbi := D.representativePairBody.liftLooseBVars 0 1
    | throwError "expected exact actual extending m binder"
  let .forallE fn ft r fbi := r | throwError "expected actual weighted f binder"
  let .forallE hn ht _ hbi := r | throwError "expected actual representative equality binder"
  let some (ty,lhs,rhs) := ht.eq? | throwError "not actual representative equality"
  let ty := ty.liftLooseBVars 0 1
  let lhs := lhs.liftLooseBVars 0 1
  let rhs := rhs.liftLooseBVars 0 1
  -- Within m,f,hf and hPair, the small actual K,d,t,m telescope:
  let args7 := #[mkBVar 15,mkBVar 14,mkBVar 13,mkBVar 12,mkBVar 11,mkBVar 10,mkBVar 2]
  let raw := D.scopeReadback.instantiateRev args7
  let hRep := mkAppN (mkConst ``actual_named_rank_pair_scope_representative_to_readback_eq D.us) args7
  let he := mkAppN (mkConst ``Eq.trans [D.eqLevel]) #[ty,lhs,rhs,raw,mkBVar 0,hRep]
  let proof := mkAppN (mkBVar 3) #[mkBVar 2,mkBVar 1,he]
  let body := Expr.lam mn mt (.lam fn ft (.lam hn ht proof hbi) fbi) mbi
  let valueBody := Expr.lam `hPair pair body .default
  let some t := actualRawRangeCloseAs false 12 D.pairTel typeBody | throwError "actual original pair theorem type closure"
  let some value := actualRawRangeCloseAs true 12 D.pairTel valueBody | throwError "actual original pair proof closure"
  return (D.levelNames,t,value)

run_cmd
  liftTermElabM do
    let (ls,t,value) ← actualNamedRankPairFinalSpec
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_Coble_actual_named_rank_representative_pair,
      levelParams := ls,type := t,value := value
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
