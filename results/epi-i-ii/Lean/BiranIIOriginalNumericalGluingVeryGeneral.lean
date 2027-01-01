import BiranIIOriginalSameLVeryGeneralNumericFamily
import BiranIINativeOriginalCountableDirectionDriftModel
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Lean.Elab.Command

/-! The actual original surface and the original prescribed directions.
Choose the countable model/actual centered affine charts and then their
same enlargement and drift by the existing checked model theorem. Use
the canonical algebraic closure of the *same* formal fraction field.
Feed the actual same-l given-model numerical theorem without an added
genericity, model, conjugation, curve, or rank premise. All choices of
model, original charts, physical branch and the very-general set
precede every real divisor coefficient. -/
namespace BiranII.OriginalNumericalGluingVeryGeneral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
open BiranII.NativeRelativeScalarSection
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option autoImplicit false
noncomputable section
universe u w w'

private abbrev actualOriginalFrac (k : Type u) [Field k] := FractionRing (PowerSeries k)
private abbrev actualOriginalClosure (k : Type u) [Field k] :=
  AlgebraicClosure (actualOriginalFrac k)
private abbrev fieldCarrier {k : Type u} [Field k] (S : Subfield k) : Type u := S
private abbrev chartCarrier {ι : Type w} (A : ι → CommRingCat.{u}) :
    ι → Type u := fun i => A i

private theorem fracCharZero (k : Type u) [Field k] [CharZero k] :
    CharZero (actualOriginalFrac k) :=
  charZero_of_injective_ringHom (algebraMap k (actualOriginalFrac k)).injective

private def emptyCoefficients (k : Type u) : Set k := ∅
private theorem emptyCoefficients_countable (k : Type u) :
    (emptyCoefficients k).Countable := Set.countable_empty
private theorem originalDimension {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) [IsIntegral Y] [SmoothOfRelativeDimension 2 π] :
    topologicalKrullDim Y = 2 :=
  topologicalKrullDim_eq_of_smoothOfRelativeDimension π

private theorem originalSmooth {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] : Smooth π :=
  SmoothOfRelativeDimension.smooth (n := 2) (f := π)

private theorem actualGeomBase {S k : Type u} [Field S] [Field k]
    {Y Y₁ : Scheme.{u}} (π : Y ⟶ Spec (.of k)) (π₁ : Y₁ ⟶ Spec (.of S))
    [GeometricallyIntegral π₁] (b : Y ⟶ Y₁)
    {ν : Spec (.of k) ⟶ Spec (.of S)} (H : IsPullback b π π₁ ν) :
    GeometricallyIntegral π :=
  MorphismProperty.of_isPullback (P := @GeometricallyIntegral) H inferInstance

private def flatDirections {ι : Type w} {Marks : ι → Type w'} {S : Type u}
    (v : (Σ i, Marks i) → Fin 2 → S) : (Σ i, Marks i) × Fin 2 → S :=
  fun a => v a.1 a.2

private theorem actualDirectionRead {k : Type u} [Field k] (S : Subfield k)
    {ι : Type w} {Marks : ι → Type w'}
    (dir : (Σ i, Marks i) → Fin 2 → k) (d : (Σ i, Marks i) → Fin 2 → S)
    (h : ∀ a j, (d a j : k) = dir a j) :
    ∀ a j, dir a j = algebraMap S k (flatDirections d (a,j)) :=
  fun a j => (h a j).symm

-- The original surface, points and distinct inner affine tangent-plane
-- directions. Smooth relative dimension two is the original smooth
-- surface; projectivity is the actual original structure over k.
private def originalInputs : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [Uncountable k] [IsAlgClosed k]
    {Y : Scheme.{u}} (π : Y ⟶ Spec (.of k)) [IsProper π]
    [IsIntegral Y] [SmoothOfRelativeDimension 2 π]
    (_hProjective : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type w} [Finite ι] (p : ι → (Spec (.of k) ⟶ Y))
    (_hbase : ∀ i, p i ≫ π = 𝟙 _)
    (_hDistinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    {Marks : ι → Type w'} [Finite (Σ i, Marks i)]
    (dir : (Σ i, Marks i) → Fin 2 → k)
    (_hDir : ∀ i, Pairwise (fun a b : Marks i => dir ⟨i,a⟩ ≠ dir ⟨i,b⟩)),
    True
end

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
private abbrev Pair := Expr × Expr
private abbrev Env := Array (Name × Expr)

structure OuterDonors where
  model : Name
  given : Name

private inductive ReadStep
  | witness (n : Name)
  | conjunct (n : Name)
  | argument (n : Name)

private def equalName (a b : Name) : Bool :=
  a == b || a == Name.mkSimple ("_" ++ b.toString) ||
  b == Name.mkSimple ("_" ++ a.toString)

private def findValue (env : Env) (n : Name) : MetaM Expr := do
  for (m,x) in env.reverse do
    if equalName m n then return x
  throwError "Original model-first actual operand absent: {n}"

private def constAt (name : Name) : MetaM Pair := do
  let d ← getConstInfo name
  let lv := d.levelParams.map fun n => Level.param (if n == `v then `w' else n)
  let c := mkConst d.name lv
  return (c,← inferType c)

private def checked (e : Expr) : MetaM Unit := do
  match Lean.Kernel.check (← getEnv) (← getLCtx) e with
  | .ok _ => pure ()
  | .error err => throwError "Original model-first actual kernel precheck: {err.toMessageData (← getOptions)}"

/-- Read the type of an actual application in its local context.
The kernel has checked the donor, and checks its instantiation here. -/
private def resultType (p : Expr) : MetaM Expr := do
  match Lean.Kernel.check (← getEnv) (← getLCtx) p with
  | .ok t => return t
  | .error err => throwError "Actual instantiation: {err.toMessageData (← getOptions)}"

private partial def endsInExists (t : Expr) : Bool :=
  match t.consumeMData with
  | .letE _ _ _ body _ => endsInExists body
  | t => t.getAppFn.isConstOf ``Exists

private def rawAnd (t p : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  unless t.getAppFn.isConstOf ``And do
    throwError "Expected actual Shared model conjunction, found {t.getAppFn}"
  let a := t.getAppArgs
  return (a[0]!,a[1]!,
    Expr.proj ``And 0 p, Expr.proj ``And 1 p)

/-- Consume the exact frozen Shared witness telescope. These are real
    existential choices/projections from its checked proof, not additional
    hypotheses. Never reduce the polynomial/chart geometry merely to find
    a proof. The explicit sequence checks constructor identities. -/
private partial def readSteps (steps : List ReadStep) (t p : Expr)
    (env : Env) (ctx : Array Expr)
    (go : Env → Array Expr → Expr → Expr → MetaM Pair) : MetaM Pair := do
  match t.consumeMData with
  | .letE n dom val body nd =>
    withLetDecl n dom val (fun x =>
      readSteps steps (body.instantiate1 x) p (env.push (n.eraseMacroScopes,x))
        (ctx.push x) go) (nondep := nd)
  | t =>
    match steps with
    | [] => go env ctx t p
    | step :: rest =>
      match step with
      | .witness name =>
        unless t.getAppFn.isConstOf ``Exists do
          throwError "Expected actual Shared witness {name}, found {t.getAppFn}"
        let a := t.getAppArgs
        let .lam _ dom body _ := a[1]!.consumeMData
          | throwError "Actual Shared witness predicate not lambda: {name}"
        let lv := t.getAppFn.constLevels!
        let x := mkAppN (mkConst ``Classical.choose lv) #[a[0]!,a[1]!,p]
        let hp := mkAppN (mkConst ``Classical.choose_spec lv) #[a[0]!,a[1]!,p]
        withLetDecl name dom x fun v =>
          withLetDecl (Name.mkSimple ("actualSpec_" ++ name.toString))
            (body.instantiate1 v) hp fun h =>
              readSteps rest (body.instantiate1 v) h
                (env.push (name,v)) (ctx ++ #[v,h]) go
      | .conjunct name =>
        let (l,r,hl,hr) ← rawAnd t p
        withLetDecl name l hl fun x =>
          withLetDecl (Name.mkSimple ("actualRest_" ++ name.toString)) r hr fun z =>
            readSteps rest r z (env.push (name,x)) (ctx ++ #[x,z]) go
      | .argument name =>
        let .forallE _ _ body _ := t
          | throwError "Expected actual Shared direction argument {name}"
        let v ← findValue env name
        readSteps rest (body.instantiate1 v) (mkApp p v) env ctx go

private def actualModelSteps : List ReadStep := [
  .witness `oldField, .witness `oldCount, .witness `oldClosed,
  .witness `Y₀, .witness `π₀, .witness `a₀, .witness `p₀, .witness `base₀,
  .conjunct `contained, .conjunct `cart₀, .conjunct `oldMarkProjection,
  .conjunct `oldDistinct, .conjunct `oldProper, .conjunct `oldSmooth,
  .conjunct `oldIntegral, .conjunct `oldGeom,
  .witness `sourceChartRings, .witness `sourceChartAlgebras,
  .witness `v₀, .witness `hv₀, .witness `open₀, .witness `owns₀,
  .witness `coord₀,
  .conjunct `avoid₀, .conjunct `eta₀, .conjunct `ker₀, .conjunct `countChart₀,
  .witness `vD, .witness `openD, .witness `hv, .witness `owns,
  .conjunct `chartCartD, .conjunct `avoid, .conjunct `hCoord, .conjunct `hKer,
  .conjunct `chartRetractionD,
  .argument `dir, .argument `hDir,
  .witness `enlargedField, .witness `hle, .witness `dir₁, .witness `drift,
  .witness `b, .witness `p₁, .witness `base₁,
  .conjunct `enlargedCount, .conjunct `enlargedClosed,
  .conjunct `dirRead, .conjunct `dirDistinct, .conjunct `hDriftAI,
  .conjunct `quadraticAI, .conjunct `H₁, .conjunct `sameY,
  .conjunct `oldMarkRead₁, .conjunct `newMarkRead₁,
  .conjunct `proper₁, .conjunct `smooth₁, .conjunct `geom₁,
  .witness `v₁, .witness `open₁, .witness `hv₁, .witness `owns₁,
  .conjunct `chartCart₁, .conjunct `avoid₁, .conjunct `distinct₁,
  .conjunct `hEta₁, .conjunct `ker₁, .conjunct `retraction₁,
  .witness `vN, .witness `openN, .witness `hvN, .witness `ownsN,
  .conjunct `chartCartN, .conjunct `etaN, .conjunct `kerN,
  .conjunct `hSame ]

private def rightRows (p : Expr) : MetaM Expr := do
  let t ← inferType p
  let .forallE n dom body bi := t.consumeMData
    | throwError "Expected exact Shared chart square rows"
  withLocalDecl n bi dom fun i => do
    let (_,_,_,right) ← rawAnd (body.instantiate1 i) (mkApp p i)
    mkLambdaFVars #[i] right

private partial def applyUntilResult (t p : Expr) (env : Env) (ctx : Array Expr)
    (get : Name → Expr → BinderInfo → MetaM Expr)
    (go : Env → Array Expr → Expr → Expr → MetaM Pair) : MetaM Pair := do
  if endsInExists t && t.isLet then return ← go env ctx t p
  match t.consumeMData with
  | .forallE n dom body bi =>
    let x ← get n.eraseMacroScopes dom bi
    applyUntilResult (body.instantiate1 x) (mkApp p x) env ctx get go
  | .letE n dom val body nd =>
    withLetDecl n dom val (fun x =>
      applyUntilResult (body.instantiate1 x) p (env.push (n.eraseMacroScopes,x))
        (ctx.push x) get go) (nondep := nd)
  | t => go env ctx t p

/-- Name each selected component over exactly the original data. This keeps
the kernel from substituting a long dependent telescope of nested choices
when checking the closed statement. The last parameter of each component is a proof of the model existence statement.
Both calls check the same generic definitions and supply their own proof.
This parameter is applied before either theorem is closed. -/
private def closeTelescope (selected : Expr) (ctx : Array Expr) (t p : Expr) :
    MetaM Pair := do
  let levels := (← getConstInfo ``originalInputs).levelParams
  let mut params : Array Expr := #[]
  let mut xs : Array Expr := #[]
  let mut vs : Array Expr := #[]
  for x in ctx do
    let loc ← x.fvarId!.getDecl
    if let some v := loc.value? (allowNondep := true) then
      let name := `BiranII.OriginalNumericalGluingVeryGeneral.OriginalData ++
        Name.mkSimple s!"part{xs.size}_{loc.userName.eraseMacroScopes}"
      let a := loc.type.replaceFVars xs vs
      let b := v.replaceFVars xs vs
      let ty ← mkForallFVars params a
      let body ← mkLambdaFVars params b
      unless !ty.hasFVar && !body.hasFVar do
        throwError "Local dependency outside the original datum at {name}"
      if let some old := (← getEnv).find? name then
        unless old.levelParams == levels && old.type == ty &&
            old.value? (allowOpaque := true) == some body && !old.isAxiom do
          throwError "Different generic component {name}"
      else if ← isProp a then
        addDecl (.thmDecl {name, levelParams := levels, type := ty, value := body})
      else
        addDecl (.defnDecl {name, levelParams := levels, type := ty, value := body, hints := .regular (xs.size + 1).toUInt32, safety := .safe})
      xs := xs.push x
      vs := vs.push (mkAppN (mkConst name (levels.map Level.param)) params)
    else
      unless xs.isEmpty do throwError "Unexpected premise in chosen model"
      params := params.push x
  unless params.size == 21 do throwError "Unexpected original binder count {params.size}"
  let h := params.back!
  let inputs := params.pop
  let instantiate := fun e : Expr => (e.replaceFVars xs vs).replaceFVar h selected
  return (← mkForallFVars inputs (instantiate t), ← mkLambdaFVars inputs (instantiate p))

private def finishOriginal (ds : OuterDonors) (env : Env) (ctx : Array Expr) : MetaM Pair := do
  let k ← findValue env `k
  let R₀ ← mkAppM ``fieldCarrier #[← findValue env `oldField]
  let S ← mkAppM ``fieldCarrier #[← findValue env `enlargedField]
  let Kη ← mkAppOptM ``actualOriginalClosure #[some k,none]
  let A₀ ← mkAppM ``chartCarrier #[← findValue env `sourceChartRings]
  let dir ← findValue env `dir
  let d ← findValue env `dir₁
  let dir₀ ← mkAppM ``flatDirections #[d]
  let hDirRead ← mkAppM ``actualDirectionRead
    #[← findValue env `enlargedField,dir,d,← findValue env `dirRead]
  let hVN ← rightRows (← findValue env `chartCartN)
  let hGeom ← mkAppM ``actualGeomBase #[← findValue env `π,← findValue env `π₁,
    ← findValue env `b,← findValue env `H₁]
  let tGeom ← inferType hGeom
  withLetDecl `actualOriginalGeomIntegral tGeom hGeom fun hGeom => do
    let ctx := ctx.push hGeom
    let vals : Env := #[ (`R₀,R₀),(`S,S),(`Kη,Kη),(`A₀,A₀),
      (`dir₀,dir₀),(`hDirRead,hDirRead),(`hVN,hVN),
      (`hCoord,← findValue env `hCoord) ]
    let get (n : Name) (dom : Expr) (bi : BinderInfo) : MetaM Expr := do
      if let some (_,v) := vals.find? (fun a => equalName a.1 n) then return v
      if bi.isInstImplicit && dom.getAppFn.isConstOf ``CharZero then
        return ← mkAppOptM ``fracCharZero #[some k,none,none]
      if bi.isInstImplicit then synthInstance dom
      else findValue env n
    let (given,givenTy) ← constAt ds.given
    applyUntilResult givenTy given env ctx get fun _ ctx t p => do
      unless endsInExists t do
        throwError "Expected original actual very-general family terminal after given model"
      -- Keep the terminal lets exactly as they occur in the conclusion
      -- of the checked application. Its hypotheses have all been supplied.
      let givenResult ← resultType p
      unless endsInExists givenResult do throwError "Expected an actual terminal existential"
      closeTelescope (← findValue env `selectedModelProof) ctx givenResult p

private def originalModel (ds : OuterDonors) (env : Env) (ctx : Array Expr) : MetaM Pair := do
  let k ← findValue env `k
  let hSmooth ← mkAppOptM ``originalSmooth #[none,none,none,some (← findValue env `π),none]
  let hDim ← mkAppOptM ``originalDimension #[none,none,none,some (← findValue env `π),none,none]
  let s ← mkAppM ``emptyCoefficients #[k]
  let hs ← mkAppM ``emptyCoefficients_countable #[k]
  let (model,modelTy) ← constAt ds.model
  let get (n : Name) (dom : Expr) (bi : BinderInfo) : MetaM Expr := do
    if n == `K then pure k
    else if bi.isInstImplicit && dom.getAppFn.isConstOf ``Smooth then pure hSmooth
    else if n == `hDim then pure hDim
    else if n == `s then pure s
    else if n == `hs then pure hs
    else if bi.isInstImplicit then synthInstance dom
    else findValue env n
  applyUntilResult modelTy model env ctx get fun env ctx t p =>
    withLocalDeclD `datum t fun h =>
      readSteps actualModelSteps t h (env.push (`selectedModelProof,p)) (ctx.push h)
        fun env ctx _ _ => finishOriginal ds env ctx

private partial def openOriginal (ds : OuterDonors) (t : Expr)
    (env : Env) (ctx : Array Expr) : MetaM Pair := do
  match t.consumeMData with
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun x =>
      openOriginal ds (body.instantiate1 x) (env.push (n.eraseMacroScopes,x)) (ctx.push x)
  | .letE n dom val body nd =>
    withLetDecl n dom val (fun x =>
      openOriginal ds (body.instantiate1 x) (env.push (n.eraseMacroScopes,x)) (ctx.push x))
      (nondep := nd)
  | _ => originalModel ds env ctx

/-- Both public and independent literal proofs use real actual donor
    theorems with different proof/type sources. No reading the primary
    result type or assumed equality of the marked geometries. -/
def buildOriginalModelFirst (ds : OuterDonors) : MetaM (List Name × Expr × Expr) := do
  let info ← getConstInfo ``originalInputs
  let ty ← whnf (mkConst info.name (info.levelParams.map Level.param))
  let (t,p) ← openOriginal ds ty #[] #[]
  let t ← instantiateMVars t
  let p ← instantiateMVars p
  unless !t.hasFVar && !t.hasLooseBVars && !t.hasMVar &&
      !p.hasFVar && !p.hasLooseBVars && !p.hasMVar do
    throwError "Actual original model-first expression is not closed"
  checked t
  checked p
  return (info.levelParams,t,p)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
run_cmd do
  let ds : OuterDonors := {
    model := ``BiranII.NativeOriginalCountableDirectionDriftModel.actual_native_exists_original_countable_direction_drift_model
    given := ``BiranII.OriginalSameLVeryGeneralNumericFamily.actual_original_same_l_very_general_numeric_family }
  let (levels,t,p) ← liftTermElabM <| buildOriginalModelFirst ds
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalNumericalGluingVeryGeneral.actual_original_numerical_gluing_very_general
    levelParams := levels,type := t,value := p })

end BiranII.OriginalNumericalGluingVeryGeneral
