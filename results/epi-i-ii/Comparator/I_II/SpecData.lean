import Lean.Elab.Command
import Lean.Util.FoldConsts

/-! A data format for a closed, universe-specialized Lean proposition.
Each node can only refer to earlier nodes. No proof or declaration is loaded. -/
namespace EPI.I_II.ReferenceData
open Lean

inductive Part where
  | s (value : String)
  | n (value : Nat)
  deriving ToJson, FromJson, Inhabited

abbrev Symbol := Array Part

def toName (s : Symbol) : Name :=
  s.foldl (fun n p => match p with
    | .s v => .str n v
    | .n v => .num n v) Name.anonymous

inductive U where
  | z
  | s (a : U)
  | m (a b : U)
  | i (a b : U)
  deriving ToJson, FromJson, Inhabited

def level : U → Level
  | .z => .zero
  | .s a => .succ (level a)
  | .m a b => .max (level a) (level b)
  | .i a b => .imax (level a) (level b)

inductive Node where
  | b (v : Nat)
  | s (l : U)
  | c (n : Symbol) (ls : List U)
  | a (f x : Nat)
  | l (n : Symbol) (t b kind : Nat)
  | p (n : Symbol) (t b kind : Nat)
  | e (n : Symbol) (t v b : Nat) (nonDep : Bool)
  | j (n : Symbol) (field obj : Nat)
  | n (v : Nat)
  | t (v : String)
  deriving ToJson, FromJson, Inhabited

def kind : Nat → Except String BinderInfo
  | 0 => .ok .default
  | 1 => .ok .implicit
  | 2 => .ok .strictImplicit
  | 3 => .ok .instImplicit
  | _ => .error "Invalid binder kind"

def nodeExpr (xs : Array Expr) (n : Node) : Except String Expr := do
  let ref (i : Nat) : Except String Expr :=
    if h : i < xs.size then .ok xs[i] else .error "Invalid node reference"
  match n with
  | .b v => return .bvar v
  | .s l => return .sort (level l)
  | .c s ls => return .const (toName s) (ls.map level)
  | .a f x => return .app (← ref f) (← ref x)
  | .l s t b k => return .lam (toName s) (← ref t) (← ref b) (← kind k)
  | .p s t b k => return .forallE (toName s) (← ref t) (← ref b) (← kind k)
  | .e s t v b d => return .letE (toName s) (← ref t) (← ref v) (← ref b) d
  | .j s i o => return .proj (toName s) i (← ref o)
  | .n i => return .lit (.natVal i)
  | .t s => return .lit (.strVal s)

def readStatement (file : System.FilePath) : IO Expr := do
  let mut table : Array Expr := #[]
  let f ← IO.FS.Handle.mk file .read
  repeat
    let line ← f.getLine
    if line.isEmpty then break
    let j ← IO.ofExcept (Json.parse line)
    let row ← IO.ofExcept (fromJson? (α := Node) j)
    let e ← IO.ofExcept (nodeExpr table row)
    table := table.push e
  let some e := table.back? | throw <| IO.userError "Empty target"
  return e

end EPI.I_II.ReferenceData
