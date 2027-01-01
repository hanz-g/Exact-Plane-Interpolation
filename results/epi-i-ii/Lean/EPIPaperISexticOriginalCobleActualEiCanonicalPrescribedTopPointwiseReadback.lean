import EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopWithLocalFactorExists
import Lean.Elab.Command

/-! The actual native variable geometrical result, but *only* its
    individual coefficient equality at a supplied actual hV and k.
    The denominator and contact inclusion are supplied by the independent
    actual local geometry in the final two-branch consumer; neither
    existential witness is computational data. This theorem eliminates
    the existential packaging of the entire branch top before the
    chosen-record specialization. Same marked native residue/map,
    same coefficient and original index, no changed field or source. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
universe u

theorem stage18_pointwise_eq_from_native_top_exists
    {D V : Prop} {I : Type u} (P : V → I → Prop)
    (h : ∃ _hD : D, ∃ hV : V, ∀ k : I, P hV k)
    (hV : V) (k : I) : P hV k := by
  obtain ⟨_, w, hw⟩ := h
  exact hw k

open Lean Lean.Meta Lean.Elab.Command
namespace Stage18NativeTopPointwise

def zetaOnlyTop : Nat → Expr → Expr
  | 0, e => e
  | n+1, .letE _ _ val body _ => zetaOnlyTop n (body.instantiate1 val)
  | n+1, .mdata _ body => zetaOnlyTop n body
  | _, e => e

def getExists (e : Expr) : Option (Expr × Name × Expr × BinderInfo) :=
  match zetaOnlyTop 12 e with
  | .app (.app (.const n _) d) (.lam nm _ body bi) =>
      if n == ``Exists then some (d,nm,body,bi) else none
  | _ => none

def closeNative (lam : Bool) (xs : Array Expr) (body : Expr) : MetaM Expr := do
  let mut ret := body
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    let b := ret.abstract #[x]
    ret := if lam then .lam d.userName d.type b d.binderInfo
      else .forallE d.userName d.type b d.binderInfo
  pure ret

-- No throwError or generated Meta exception specialization inside
-- the helper. Every structural mismatch returns none; the
-- outer run_cmd fails closed and performs the actual kernel addDecl.
def buildPointwise (supplier : ConstantInfo) (parent : Name) : MetaM (Option (Expr × Expr)) := do
  let us := supplier.levelParams.map Level.param
  forallTelescope supplier.type fun xs result => do
    unless xs.size == 20 do
      return none
    let names : Array Name := #[`i,`d,`t,`b,`x,`hx,`hu,`e,`he,`r,`ha,`hb,`m,`c,`hc,`hLoc]
    let mut namesOk := true
    for j in [:names.size] do
      let q ← xs[j+4]!.fvarId!.getDecl
      if q.userName != names[j]! then
        namesOk := false
    unless namesOk do
      return none
    let some (D,_nmD,bodyD,_biD) := getExists result
      | do
        return none
    withLocalDecl `unusedActualDenominator .default D fun hD => do
      let some (V,_nmV,bodyV,biV) := getExists (bodyD.instantiate1 hD)
        | do
          return none
      unless !V.containsFVar hD.fvarId! do
        return none
      withLocalDecl `hV biV V fun hV => do
        let .forallE _ I bodyI biI := zetaOnlyTop 12 (bodyV.instantiate1 hV)
          | do
            return none
        unless !I.containsFVar hD.fvarId! && !I.containsFVar hV.fvarId! do
          return none
        unless I.getAppFn.isConstOf ``Fin && I.getAppArgs.size == 1 do
          return none
        withLocalDecl `k biI I fun k => do
          let eq := zetaOnlyTop 12 (bodyI.instantiate1 k)
          unless eq.getAppFn.isConstOf ``Eq && eq.getAppArgs.size == 3 &&
              !eq.containsFVar hD.fvarId! do
            return none
          let P ← closeNative true #[hV,k] eq
          let h := mkAppN (mkConst parent us) xs
          let p := mkAppN (mkConst ``stage18_pointwise_eq_from_native_top_exists [Level.zero])
            #[D,V,I,P,h,hV,k]
          let outer := xs ++ #[hV,k]
          let ty ← closeNative false outer eq
          let pf ← closeNative true outer p
          unless !ty.hasFVar && !pf.hasFVar && !ty.hasLooseBVars && !pf.hasLooseBVars do
            return none
          pure (some (ty,pf))

end Stage18NativeTopPointwise

run_cmd
  liftTermElabM do
    let parent := ``original_coble_actual_Ei_canonical_prescribed_top_with_local_factor_exists
    let supplier ← getConstInfo parent
    let some (ty,pf) ← Stage18NativeTopPointwise.buildPointwise supplier parent
      | throwError "exact actual pointwise variable native extraction failed closed"
    Lean.addDecl (.thmDecl {
      name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_coble_actual_Ei_canonical_prescribed_top_pointwise_readback,
      levelParams := supplier.levelParams, type := ty, value := pf
    })

end EPIPaperISexticProj.E0AlgebraicSpecialization
