import Lean

/-! Construct the composite expression. The declaration and the independent check of its type are separate. -/
open Lean
set_option autoImplicit false
namespace EPISharedActualRowRawCompositeHelpers

partial def zetaHead (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => zetaHead (b.instantiate1 v)
  | x => x

def instTelescope (ty : Expr) (args : Array Expr) : Except String Expr := do
  let mut t := ty
  for x in args do
    let .forallE _ _ b _ := t.consumeMData | throw "expected actual raw forall binder"
    t := b.instantiate1 x
  return zetaHead t

def checkedEqBody (c : TheoremVal) (name : Name) (levels : List Level)
    (args : Array Expr) : Except String (Expr × Array Expr) := do
  unless c.levelParams.length == levels.length do throw "unexpected actual row theorem universes"
  let t ← instTelescope c.type args
  unless t.isAppOfArity ``Eq 3 do throw "actual row theorem does not have raw section equality"
  return (mkAppN (mkConst name levels) args,t.getAppArgs)

def arrowAndIso (appName : Name) (lhs : Expr) (iso : Name) (isoArity : Nat) :
    Except String (Array Expr × Expr) := do
  let some arrow := Lean.Expr.find? (fun x =>
    x.isAppOfArity appName 5 &&
      (Lean.Expr.find? (fun y => y.isAppOfArity iso isoArity) x.getAppArgs[3]!).isSome) lhs
    | throw "missing exact native Hom.app for original actual iso"
  let args := arrow.getAppArgs
  let some i := Lean.Expr.find? (fun y => y.isAppOfArity iso isoArity) args[3]!
    | throw "missing exact original actual iso operand"
  return (args,i)

def pureArgs (nm : Name) (lhs : Expr) : Except String (Array Expr) := do
  let some p := Lean.Expr.find? (fun x => x.isAppOfArity nm 5) lhs
    | throw "missing original pure tensor section occurrence"
  return p.getAppArgs

-- The exact independent schema already fixes the raw binder domains.
-- Build the proof with de Bruijn variables, then close its type/proof
-- under those same schema binders. No elaborated MetaM helper and
-- no inferred dependent telescope conversion.
def closeRow : Nat → Expr → Expr → Bool → Except String Expr
  | 0, t, e, _ =>
      if t.consumeMData == .sort .zero then .ok e
      else .error "independent schema does not end in Prop"
  | n+1, t, e, isLambda =>
      match t.consumeMData with
      | .forallE name dom tail bi => do
        let rest ← closeRow n tail e isLambda
        pure (if isLambda then .lam name dom rest bi else .forallE name dom rest bi)
      | _ => .error "original row must have fifteen schema binders"

end EPISharedActualRowRawCompositeHelpers
