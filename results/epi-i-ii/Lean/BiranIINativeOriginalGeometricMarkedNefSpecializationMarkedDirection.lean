import BiranIINativeOriginalDncFormalBranchSpecializationMarkedDirection
import BiranIINativeOriginalGeometricGenericMarkedClass
import BiranIINativeChosenGeometricMarkedSpecialization
import Lean.Elab.Command

/-! Raw composition of the exact original fixed formal branch, concrete
Frac-to-K marked model and typed chosen-model receiver. The full original
parameter telescope is retained from strict sources, with no new assumed
specialization or marked-model existence. -/
namespace BiranII.NativeOriginalGeometricMarkedNefSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback BiranII.NativeDncPrimeBranchSpecialization
open BiranII.NativeGeometricGenericMarkedModelNefDetectors
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w w'

private abbrev actualFrac (k : Type u) [Field k] := FractionRing (PowerSeries k)
private abbrev actualFracField (k : Type u) [Field k] : Field (actualFrac k) := inferInstance
private abbrev actualFracAlgebra (k : Type u) [Field k] : Algebra (PowerSeries k) (actualFrac k) := inferInstance
private abbrev actualFracIsFractionRing (k : Type u) [Field k] : IsFractionRing (PowerSeries k) (actualFrac k) := inferInstance
private def homDom {X Y : Scheme.{u}} (_f : X ⟶ Y) : Scheme.{u} := X
private def actComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) := f ≫ g
private theorem actGenericAssoc {X B F K G : Scheme.{u}} (pA : X ⟶ B)
    (aF : F ⟶ B) (aFK : K ⟶ F) (jA : X ⟶ G) :
    (pullback.fst (pullback.snd pA aF) aFK ≫ pullback.fst pA aF) ≫ jA =
      pullback.fst (pullback.snd pA aF) aFK ≫ (pullback.fst pA aF ≫ jA) :=
  Category.assoc _ _ _

private def actVerticalClasses {ι : Type w} {Z G : Scheme.{u}}
    (V : ι → Z.IdealSheafData) (hV : ∀ i, (V i).IsEffectiveCartier) (qV : G ⟶ Z) :
    ι → LineBundleClass G :=
  fun i => LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf)

private def oldStrict {k : Type u} [Field k] {ι : Type w} {Marks : ι → Type w'}
    {P : Option ι → Scheme.{u}} {G Y : Scheme.{u}}
    {jPrime : ∀ b, P b ⟶ G} {rPrime : ∀ b, P b ⟶ Spec (CommRingCat.of k)}
    {fY : G ⟶ Y}
    {Drel : NativeRealPic Y → (ι → ℝ) → ((Σ i, Marks i) → ℝ) → NativeRealPic G}
    {H : (Σ i, Marks i) → LineBundleClass G}
    (branch : ∀ b, NativeDncPrimeBranch k (jPrime b) (rPrime b) fY Drel H b)
    (D₀ : NativeRealPic Y) (nV : ι → ℝ) (n : (Σ i, Marks i) → ℝ) : Prop :=
  ActualNativeRealClosedCurveTest k (branch none).ground ((branch none).classAt D₀ nV n)
    (fun x => 0 < x)

private def innerStrict {k : Type u} [Field k] {ι : Type w} {Marks : ι → Type w'}
    {P : Option ι → Scheme.{u}} {G Y : Scheme.{u}}
    {jPrime : ∀ b, P b ⟶ G} {rPrime : ∀ b, P b ⟶ Spec (CommRingCat.of k)}
    {fY : G ⟶ Y}
    {Drel : NativeRealPic Y → (ι → ℝ) → ((Σ i, Marks i) → ℝ) → NativeRealPic G}
    {H : (Σ i, Marks i) → LineBundleClass G}
    (branch : ∀ b, NativeDncPrimeBranch k (jPrime b) (rPrime b) fY Drel H b)
    (D₀ : NativeRealPic Y) (nV : ι → ℝ) (n : (Σ i, Marks i) → ℝ) : ι → Prop :=
  fun i => ActualNativeRealClosedCurveTest k (branch (some i)).ground
    ((branch (some i)).classAt D₀ nV n) (fun x => 0 < x)
end

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
private def namedFVar (xs : Array Expr) (n : Name) : MetaM Expr := do
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    let m := d.userName.eraseMacroScopes
    if m == n || m == Name.mkSimple ("_" ++ n.toString) ||
      n == Name.mkSimple ("_" ++ m.toString) then
      return x
  throwError "Original specialization raw binder missing: {n}"

-- Read the exact original Field k local. mkAppM stops after the
-- last explicit parameter, so explicitly supply the TRAILING Field k
-- instance to every actualFrac helper using mkAppOptM.
private def rawFieldK (xs : Array Expr) (k : Expr) : MetaM Expr := do
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    let t := d.type.consumeMData
    if t.getAppFn.isConstOf ``Field && t.getAppArgs.size == 1 && t.getAppArgs[0]! == k then
      return x
  throwError "Original raw Field k instance missing"

private def rawKernelCheck (e : Expr) : MetaM Unit := do
  match Lean.Kernel.check (← getEnv) (← getLCtx) e with
  | .ok _ => pure ()
  | .error ex => throwError "Raw original kernel precheck: {ex.toMessageData (← getOptions)}"

private def rawFracApplied (nm : Name) (xs : Array Expr) (k : Expr) : MetaM Expr := do
  let fk ← rawFieldK xs k
  let app ← mkAppOptM nm #[some k,some fk]
  rawKernelCheck app
  return app

private def branchHorizontal (branch : Expr) : MetaM Expr := do
  match (← whnf (← inferType branch)).consumeMData with
  | .forallE n dom cod bi =>
    withLocalDecl n bi dom fun b => do
      let body ← whnf (cod.instantiate1 b)
      let fields := body.getAppArgs
      unless body.getAppFn.isConstOf ``NativeDncPrimeBranch && fields.size ≥ 3 do
        throwError "Expected actual original native fixed branch family"
      let out := fields[fields.size-2]!
      unless !out.containsFVar b.fvarId! do
        throwError "Original horizontal class depends on branch label"
      return out
  | _ => throwError "Original native branch not a labelled family"

private def andRead (ty proof : Expr) (right : Bool) : MetaM (Expr × Expr) := do
  let ty ← whnf ty
  unless ty.getAppFn.isConstOf ``And do
    throwError "Actual geometric witness does not have expected conjunction"
  let args := ty.getAppArgs
  let a := args[args.size-2]!
  let b := args[args.size-1]!
  return (if right then b else a,
    mkAppN (mkConst (if right then ``And.right else ``And.left)) #[a,b,proof])

private def chooseReads (ty proof : Expr) : MetaM (Expr × Expr × Expr) := do
  let (_,hPB) ← andRead ty proof false
  let (t1,p1) ← andRead ty proof true
  let (t2,p2) ← andRead t1 p1 true
  let (t3,p3) ← andRead t2 p2 true
  let (_,hd) ← andRead t3 p3 false
  let (_,hGeoWitness) ← andRead t3 p3 true
  return (hPB,hd,hGeoWitness)

private abbrev RawResult := Expr × Expr

private partial def finishBridge (bridge : Expr) (ty : Expr)
    (xs args : Array Expr) (vals : Array (Name × Expr)) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom body bi =>
    if n.eraseMacroScopes == `C then
      let t ← mkForallFVars xs ty (usedLetOnly := false) (generalizeNondepLet := false)
      let v ← mkLambdaFVars xs (mkAppN bridge args)
        (usedLetOnly := false) (generalizeNondepLet := false)
      return (← instantiateMVars t, ← instantiateMVars v)
    else
      let name := n.eraseMacroScopes
      let x ← if bi.isInstImplicit then synthInstance dom else
        match vals.find? (fun z => z.1 == name) with
        | some z => pure z.2
        | none => throwError "Typed geometric receiver argument missing: {name}"
      finishBridge bridge (body.instantiate1 x) xs (args.push x) vals
  | .letE n dom value body _ =>
    withLetDecl n dom value fun x =>
      finishBridge bridge (body.instantiate1 x) (xs.push x) args vals
  | _ => throwError "Actual geometric receiver ended before arbitrary integral curve"

private def finishGeo (bridge : Expr) (bridgeTy : Expr)
    (formalXs geoXs xs : Array Expr) (geoTy geoProof hSpec : Expr) : MetaM RawResult := do
  withLetDecl `hConcreteGeo geoTy geoProof fun hGeo => do
    let (hPB,hd,hW) ← chooseReads geoTy hGeo
    let k ← namedFVar formalXs `k
    let K ← namedFVar formalXs `Kη
    let Y ← namedFVar formalXs `Y
    let π ← namedFVar formalXs `π
    let ι ← namedFVar formalXs `ι
    let Marks ← namedFVar formalXs `Marks
    let pA ← namedFVar formalXs `pA
    let jA ← namedFVar formalXs `jA
    let fY ← namedFVar formalXs `fY
    let aF ← namedFVar formalXs `aF
    let aFK ← namedFVar formalXs `aFK
    let jGeom ← namedFVar formalXs `jK
    let qV ← namedFVar formalXs `qV
    let Vgen ← namedFVar formalXs `Vgen
    let hV ← namedFVar formalXs `hV
    let branch ← namedFVar formalXs `branch
    let D₀ ← namedFVar formalXs `D₀
    let nV ← namedFVar formalXs `nV
    let nH ← namedFVar formalXs `nH
    let H ← branchHorizontal branch
    let Vert ← mkAppM ``actVerticalClasses #[Vgen,hV,qV]
    let hJ ← mkAppM ``actGenericAssoc #[pA,aF,aFK,jA]
    let X ← mkAppM ``homDom #[pA]
    let G ← mkAppM ``homDom #[fY]
    let q ← mkAppM ``actComp #[← namedFVar geoXs `fK,← namedFVar geoXs `toY]
    let OS ← mkAppM ``oldStrict #[branch,D₀,nV,nH]
    let IS ← mkAppM ``innerStrict #[branch,D₀,nV,nH]
    let vals := #[
      (`k,k),(`K,K),(`XK,← namedFVar geoXs `XK),(`X,X),(`G,G),
      (`T,← namedFVar geoXs `TK),(`Y,Y),(`π,π),(`hY,← namedFVar formalXs `hY),
      (`rK,← namedFVar geoXs `rK),(`rT,← namedFVar geoXs `pTK),
      (`jGeom,jGeom),(`jA,jA),(`fY,fY),(`q,q),(`jK,← namedFVar geoXs `jK),
      (`hJ,hJ),(`hPB,hPB),(`ι,ι),(`Marks,Marks),(`m,← namedFVar geoXs `mK),
      (`hd,hd),(`H,H),(`Vert,Vert),(`hGeo,hW),(`D₀,D₀),(`nV,nV),(`n,nH),
      -- The checked receiver writes its final all-ideal specialization
      -- as an anonymous implication binder, whose raw Lean name is a.
      (`OldStrict,OS),(`InnerStrict,IS),(`hSpec,hSpec),(`a,hSpec)]
    finishBridge bridge bridgeTy (xs.push hGeo) #[] vals

private partial def readGeo (geo bridge : Expr) (ty bridgeTy : Expr)
    (formalXs geoXs xs args : Array Expr) (afterK : Nat) (hSpec : Expr) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom body bi =>
    let name := n.eraseMacroScopes
    if name == `hl then
      withLocalDecl `hlGeneric bi dom fun x =>
        readGeo geo bridge (body.instantiate1 x) bridgeTy formalXs geoXs
          (xs.push x) (args.push x) afterK hSpec
    else if name == `K then
      let x ← namedFVar formalXs `Kη
      readGeo geo bridge (body.instantiate1 x) bridgeTy formalXs geoXs xs (args.push x) 1 hSpec
    else if bi.isInstImplicit then
      if afterK == 3 || afterK == 4 then
        withLocalDecl n bi dom fun x =>
          readGeo geo bridge (body.instantiate1 x) bridgeTy formalXs geoXs
            (xs.push x) (args.push x) (afterK+1) hSpec
      else
        let x ← if afterK == 1 then namedFVar formalXs `actualKField
          else if afterK == 2 then namedFVar formalXs `actualFracKAlgebra
          else if dom.getAppFn.isConstOf ``Etale then namedFVar formalXs `hEtale
          else synthInstance dom
        readGeo geo bridge (body.instantiate1 x) bridgeTy formalXs geoXs xs (args.push x)
          (if afterK == 0 then 0 else afterK+1) hSpec
    else
      let x ← namedFVar formalXs name
      readGeo geo bridge (body.instantiate1 x) bridgeTy formalXs geoXs xs (args.push x) afterK hSpec
  | .letE n dom value body _ =>
    withLetDecl n dom value fun x =>
      readGeo geo bridge (body.instantiate1 x) bridgeTy formalXs
        (geoXs.push x) (xs.push x) args afterK hSpec
  | _ =>
    finishGeo bridge bridgeTy formalXs geoXs xs ty (mkAppN geo args) hSpec

private partial def formalTail (formal geo bridge : Expr)
    (ty geoTy bridgeTy : Expr) (xs args : Array Expr) (synthCount : Nat) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom body bi =>
    let name := n.eraseMacroScopes
    if name == `J then
      withLetDecl `hActualFormalCurveSpecialization ty (mkAppN formal args) fun hSpec =>
        readGeo geo bridge geoTy bridgeTy xs #[] (xs.push hSpec) #[] 0 hSpec
    else if name == `Fη then
      let k ← namedFVar xs `k
      let Frac ← rawFracApplied ``actualFrac xs k
      formalTail formal geo bridge (body.instantiate1 Frac) geoTy bridgeTy xs (args.push Frac) synthCount
    else if bi.isInstImplicit && synthCount < 3 then
      let k ← namedFVar xs `k
      let x ← match synthCount with
        | 0 => rawFracApplied ``actualFracField xs k
        | 1 => rawFracApplied ``actualFracAlgebra xs k
        | _ => rawFracApplied ``actualFracIsFractionRing xs k
      withLetDecl n dom x fun inst =>
        formalTail formal geo bridge (body.instantiate1 inst) geoTy bridgeTy
          (xs.push inst) (args.push inst) (synthCount+1)
    else if bi.isInstImplicit then
      let actualName := match synthCount with
        | 3 => `actualFracCharZero
        | 4 => `actualKField
        | 5 => `actualFracKAlgebra
        | _ => n
      withLocalDecl actualName bi dom fun x =>
        formalTail formal geo bridge (body.instantiate1 x) geoTy bridgeTy
          (xs.push x) (args.push x) (synthCount+1)
    else
      withLocalDecl n bi dom fun x =>
        formalTail formal geo bridge (body.instantiate1 x) geoTy bridgeTy
          (xs.push x) (args.push x) synthCount
  | .letE n dom value body _ =>
    withLetDecl n dom value fun x =>
      formalTail formal geo bridge (body.instantiate1 x) geoTy bridgeTy (xs.push x) args synthCount
  | _ => throwError "Formal specialization ended before actual closed curve ideal"

private partial def originalPrefix (formal geo bridge : Expr)
    (ty geoTy bridgeTy : Expr) (xs args : Array Expr) : MetaM RawResult := do
  match ty.consumeMData with
  | .forallE n dom body bi =>
    if n.eraseMacroScopes == `Fη then
      formalTail formal geo bridge ty geoTy bridgeTy xs args 0
    else
      withLocalDecl n bi dom fun x =>
        originalPrefix formal geo bridge (body.instantiate1 x) geoTy bridgeTy
          (xs.push x) (args.push x)
  | .letE n dom value body _ =>
    withLetDecl n dom value fun x =>
      originalPrefix formal geo bridge (body.instantiate1 x) geoTy bridgeTy (xs.push x) args
  | _ => throwError "Actual original formal specialization prefix missing its generic field"

set_option maxRecDepth 4096 in
run_cmd do
  let f ← getConstInfo ``BiranII.NativeOriginalDncFormalBranchSpecialization.actual_native_original_dnc_formal_branch_specialization_with_direction
  let g ← getConstInfo ``BiranII.NativeOriginalGeometricGenericMarkedClass.actual_native_original_geometric_generic_marked_class
  let h ← getConstInfo ``BiranII.NativeChosenGeometricMarkedSpecialization.actual_native_chosen_geometric_marked_specialization
  unless g.levelParams.all f.levelParams.contains && h.levelParams.all f.levelParams.contains do
    throwError "Actual original generic/formal/typed receiver universes differ"
  let fc := mkConst f.name (f.levelParams.map Level.param)
  let gc := mkConst g.name (g.levelParams.map Level.param)
  let hc := mkConst h.name (h.levelParams.map Level.param)
  let (ty,proof) ← liftTermElabM <| originalPrefix fc gc hc f.type g.type h.type #[] #[]
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
      !proof.hasFVar && !proof.hasLooseBVars && !proof.hasMVar do
    throwError "Actual raw original marked geometric specialization not closed"
  liftTermElabM <| do
    rawKernelCheck ty
    rawKernelCheck proof
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.NativeOriginalGeometricMarkedNefSpecialization.actual_native_original_geometric_marked_nef_specialization_with_direction
    levelParams := f.levelParams, type := ty, value := proof })

end BiranII.NativeOriginalGeometricMarkedNefSpecialization
