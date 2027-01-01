
import BiranIIOriginalSameLExplicitCentralBranch
import BiranIINativePhysicalProjectedChartGenericPoint
import BiranIINativeSamePhysicalBranchVGDetector
import BiranIINativeOriginalCountableDirectionDriftModel
import Lean.Elab.Command

/-! Actual original same-l family and the same countable geometric model.
The model/chart input is the explicit data delivered by the already checked
countable direction-drift theorem. The selected physical family, the
principal l, the source marking, and the original central prime roster
are retained. The final all-real detector is obtained before all weights
and every actual target marking. No new point, branch, or numerical
hypothesis is introduced. -/
namespace BiranII.OriginalSameLVeryGeneralNumericFamily
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRelativeScalarSection
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart BiranII.OriginalSurfaceAffineLabel
open BiranII.NativeRealPicardCurveReadback
open BiranII.NativeDncPrimeBranchSpecialization
open scoped AlgebraicGeometry TensorProduct BigOperators
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option autoImplicit false
noncomputable section
universe u w w'

private abbrev F (k : Type u) [Field k] := FractionRing (PowerSeries k)

private theorem fieldTower (S k K : Type u) [Field S] [Field k] [Field K]
    [Algebra S k] [Algebra (F k) K] [Algebra k K] [IsScalarTower k (F k) K] :
    let _ : Algebra S K := ((algebraMap k K).comp (algebraMap S k)).toAlgebra
    IsScalarTower S (F k) K := by
  let _ : Algebra S K := ((algebraMap k K).comp (algebraMap S k)).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change algebraMap k K (algebraMap S k x) = _
  rw [IsScalarTower.algebraMap_apply S k (F k) x,
    IsScalarTower.algebraMap_apply k (F k) K (algebraMap S k x)]

private def givenModelInputs : Prop :=
  ∀ (R₀ S k Kη : Type u) [Field R₀] [Field S] [Countable S] [IsAlgClosed S]
    [Field k] [Uncountable k] [IsAlgClosed k] [Field Kη] [IsAlgClosed Kη]
    [Algebra R₀ S] [Algebra R₀ k] [Algebra S k] [IsScalarTower R₀ S k]
    [Algebra (F k) Kη] [Algebra.IsAlgebraic (F k) Kη]
    [Algebra k Kη] [IsScalarTower k (F k) Kη] [CharZero (F k)],
    let algSK : Algebra S Kη := ((algebraMap k Kη).comp (algebraMap S k)).toAlgebra
    let towerSK : IsScalarTower S k Kη := IsScalarTower.of_algebraMap_eq' rfl
    let towerSFK : IsScalarTower S (F k) Kη := fieldTower S k Kη
    ∀ {Y Y₁ : Scheme.{u}} (π : Y ⟶ Spec (.of k)) [_hY : IsProper π]
      [IsIntegral Y] [SmoothOfRelativeDimension 2 π] [GeometricallyIntegral π]
      (_hProjective : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
      (π₁ : Y₁ ⟶ Spec (.of S)) [IsProper π₁] [GeometricallyIntegral π₁]
      [LocallyOfFiniteType π₁] [IsSeparated π₁]
      (b : Y ⟶ Y₁)
      (_H₁ : IsPullback b π π₁ (Spec.map (CommRingCat.ofHom (algebraMap S k))))
      {ι : Type w} [Finite ι] (p : ι → (Spec (.of k) ⟶ Y))
      (hbase : ∀ i, p i ≫ π = 𝟙 _)
      {Marks : ι → Type w'} [Finite (Σ i, Marks i)]
      (A₀ : ι → Type u) [∀ i, CommRing (A₀ i)] [∀ i, Algebra R₀ (A₀ i)]
      (coord₀ : ∀ i, MvPolynomial (Fin 2) R₀ →ₐ[R₀] A₀ i)
      (vD : ∀ i, Spec (.of (k ⊗[R₀] A₀ i)) ⟶ Y)
      [∀ i, IsOpenImmersion (vD i)]
      (hv : ∀ i, vD i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[R₀] A₀ i))))
      (_avoid : ∀ i j, j ≠ i → Disjoint (Set.range (vD i)) (Set.range (p j)))
      (owns : ∀ i, Set.range (p i) ⊆ Set.range (vD i)),
      let A (i : ι) := k ⊗[R₀] A₀ i
      let v : ∀ i, Spec (.of (A i)) ⟶ Y := vD
      let coord (i : ι) : MvPolynomial (Fin 2) k →ₐ[k] A i :=
        nativeRelativeScalarSectionCoordinates (S := k) (coord₀ i)
      let I : (pullback π (originalParameterProjection k)).IdealSheafData :=
        ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker
      let _hI : I = ⨅ i,
        (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker := rfl
      ∀ (_hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
        (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
          Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
        [_hCoord : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))]
        (v₁ : ∀ i, Spec (.of (S ⊗[R₀] A₀ i)) ⟶ Y₁) [∀ i, IsOpenImmersion (v₁ i)]
        (_hv₁ : ∀ i, v₁ i ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R₀] A₀ i))))
        (_hEta₁ : ∀ i, Etale (Spec.map (CommRingCat.ofHom
          (nativeRelativeScalarSectionCoordinates (S := S) (coord₀ i)).toRingHom)))
        (vN : ∀ i, Spec (.of (k ⊗[S] (S ⊗[R₀] A₀ i))) ⟶ Y)
        (_hVN : ∀ i, vN i ≫ b = Spec.map (CommRingCat.ofHom
          (algebraMap (S ⊗[R₀] A₀ i) (k ⊗[S] (S ⊗[R₀] A₀ i)))) ≫ v₁ i)
        (_hSame : ∀ i, (Scheme.Spec.mapIso
          (Algebra.TensorProduct.cancelBaseChange R₀ S k k (A₀ i)).toRingEquiv.toCommRingCatIso.op).hom
          ≫ vN i = vD i)
        (dir drift : (Σ i, Marks i) → Fin 2 → k)
        (_hDir : ∀ i, Pairwise (fun a b : Marks i => dir ⟨i,a⟩ ≠ dir ⟨i,b⟩))
        (dir₀ : (Σ i, Marks i) × Fin 2 → S)
        (_hDirRead : ∀ (a : Σ i, Marks i) (j : Fin 2), dir a j = algebraMap S k (dir₀ (a,j)))
        (_hDriftAI : AlgebraicIndependent S (fun a : (Σ i, Marks i) × Fin 2 => drift a.1 a.2)),
        let _ : Fintype (Σ i, Marks i) := Fintype.ofFinite (Σ i, Marks i)
        let N := Fintype.card (Σ i, Marks i)
        let e : Fin N ≃ (Σ i, Marks i) := (Fintype.equivFin (Σ i, Marks i)).symm
        -- The terminal tautologies are TYPE-ONLY retention of the exact
        -- aliases; openModel never takes or uses a proof of them.
        A = A ∧ v = v ∧ coord = coord ∧ I = I ∧ e = e ∧
          algSK = algSK ∧ towerSK = towerSK ∧ towerSFK = towerSFK

private theorem actualArrowRefl {X Y : Scheme.{u}} (f : X ⟶ Y) : f = f := rfl
private abbrev actualComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) := f ≫ g
end

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
private abbrev Pair := Expr × Expr
private abbrev Env := Array (Name × Expr)

structure AssemblyDonors where
  sameL : Name
  projected : Name
  target : Name

private def lookup? (xs : Array Expr) (n : Name) : MetaM (Option Expr) := do
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    let m := d.userName.eraseMacroScopes
    if m == n || m == Name.mkSimple ("_" ++ n.toString) ||
      n == Name.mkSimple ("_" ++ m.toString) then return some x
  return none

private def lookup (xs : Array Expr) (n : Name) : MetaM Expr := do
  match ← lookup? xs n with
  | some x => pure x
  | none => throwError "Original same-l model operand absent: {n}"

private def checked (e : Expr) : MetaM Unit := do
  match Lean.Kernel.check (← getEnv) (← getLCtx) e with
  | .ok _ => pure ()
  | .error ex => throwError "Original same-l VG kernel precheck: {ex.toMessageData (← getOptions)}"

private def closeWith (ctx : Array Expr) (t p : Expr) : MetaM Pair := do
  return (← mkForallFVars ctx t (usedLetOnly := true) (generalizeNondepLet := false),
    ← mkLambdaFVars ctx p (usedLetOnly := true) (generalizeNondepLet := false))

private def edge (t p : Expr) (right : Bool) : MetaM Pair := do
  let t ← whnf t
  unless t.getAppFn.isConstOf ``And do throwError "Expected actual physical conjunction"
  let as := t.getAppArgs
  let a := as[0]!
  let b := as[1]!
  return (if right then b else a,
    Expr.proj ``And (if right then 1 else 0) p)

private def choose (t p : Expr) (n : Name)
    (go : Expr → Expr → Expr → MetaM Pair) : MetaM Pair := do
  let t ← whnf t
  unless t.getAppFn.isConstOf ``Exists do throwError "Expected actual existential {n}"
  let as := t.getAppArgs
  let .lam _ dom body _ := as[1]!.consumeMData | throwError "Actual binder for {n} absent"
  let v := mkAppN (mkConst ``Classical.choose t.getAppFn.constLevels!) #[as[0]!,as[1]!,p]
  let hp := mkAppN (mkConst ``Classical.choose_spec t.getAppFn.constLevels!) #[as[0]!,as[1]!,p]
  withLetDecl n dom v fun x =>
    withLetDecl (Name.mkSimple ("actualWitness_" ++ n.toString)) (body.instantiate1 x) hp fun hx =>
      do
        let (tOut,pOut) ← go x (body.instantiate1 x) hx
        closeWith #[x,hx] tOut pOut

private partial def lets (t p : Expr) (ctx : Array Expr)
    (go : Expr → Expr → Array Expr → MetaM Pair) : MetaM Pair := do
  match t.consumeMData with
  | .letE n dom v b nd =>
    withLetDecl n dom v (fun x => do
      let (tOut,pOut) ← lets (b.instantiate1 x) p (ctx.push x) go
      closeWith #[x] tOut pOut) (nondep := nd)
  | x => go x p ctx

private partial def applyPrefix (t p : Expr) (get : Name → Expr → BinderInfo → MetaM Expr)
    (ctx : Array Expr) (go : Expr → Expr → Array Expr → MetaM Pair) : MetaM Pair := do
  match t.consumeMData with
  | .forallE n dom b bi =>
    let x ← get n.eraseMacroScopes dom bi
    applyPrefix (b.instantiate1 x) (mkApp p x) get ctx go
  | .letE n dom v b nd =>
    withLetDecl n dom v (fun x => do
      let (tOut,pOut) ← applyPrefix (b.instantiate1 x) p get (ctx.push x) go
      closeWith #[x] tOut pOut) (nondep := nd)
  | x => go x p ctx

private def equivalentName (m n : Name) : Bool :=
  m == n || m == Name.mkSimple ("_" ++ n.toString) || n == Name.mkSimple ("_" ++ m.toString)

private def value (xs : Array Expr) (env : Env) (n : Name) (dom : Expr) (bi : BinderInfo) : MetaM Expr := do
  if bi.isInstImplicit then
    if let some (_,v) := env.find? (fun z => equivalentName z.1 n) then return v
    else synthInstance dom
  else if let some (_,v) := env.find? (fun z => equivalentName z.1 n) then pure v
  else lookup xs n

-- The target receiver quantifies its scalar tower explicitly.  Use the exact
-- composite algebra and tower already fixed in the model telescope, not
-- typeclass search for a potentially different algebra structure.
private def vgValue (xs : Array Expr) (env : Env) (n : Name) (dom : Expr)
    (bi : BinderInfo) : MetaM Expr := do
  if bi.isInstImplicit then
    let as := dom.getAppArgs
    let S ← lookup xs `S
    let k ← lookup xs `k
    let K ← lookup xs `Kη
    if dom.getAppFn.isConstOf ``Algebra && as.size ≥ 2 &&
        as[0]! == S && as[1]! == K then
      return ← lookup xs `algSK
    if dom.getAppFn.isConstOf ``IsScalarTower && as.size ≥ 3 &&
        as[0]! == S && as[1]! == k && as[2]! == K then
      return ← lookup xs `towerSK
  value xs env n dom bi

private def constAt (name : Name) : MetaM (Expr × Expr) := do
  let d ← getConstInfo name
  let levels := d.levelParams.map fun n => Level.param (if n == `v then `w' else n)
  let c := mkConst name levels
  return (c,← inferType c)


private def pullbackMap (xs : Array Expr) : MetaM Expr := do
  mkAppM ``actualComp #[← lookup xs `fK,← lookup xs `toY]

private def sameLArg (base : Array Expr) (n : Name) (dom : Expr) (bi : BinderInfo) : MetaM Expr := do
  if n == `k₀ then lookup base `S
  else if equivalentName n `hI then mkEqRefl (← lookup base `I)
  else if bi.isInstImplicit then synthInstance dom
  else lookup base n

private def originalGeoArg (base : Array Expr) (n : Name) (dom : Expr) (bi : BinderInfo) : MetaM Expr := do
  if bi.isInstImplicit then
    if dom.getAppFn.isConstOf ``Etale then lookup base `hEtBase
    else synthInstance dom
  else
    match n with
    | `K => lookup base `Kη
    | `R => inferType (← lookup base `t)
    | `r => mkAppM ``CommRingCat.Hom.hom #[← lookup base `r]
    | `V => lookup base `V'
    | `hOther | `_hOther => lookup base `hForeign
    | `hI | `_hI => mkEqRefl (← lookup base `I)
    | `hl => lookup base `hParameter
    | _ => lookup base n

private def fieldArg (base : Array Expr) (n : Name) (dom : Expr) (bi : BinderInfo) : MetaM Expr := do
  if n == `Kη || n == `K then lookup base `Kη
  else if bi.isInstImplicit then synthInstance dom
  else lookup base n

private def splitRows (t p : Expr) : MetaM Pair := do
  let .forallE n dom body bi := t.consumeMData
    | throwError "Expected exact all-mark projected coordinate row"
  withLocalDecl n bi dom fun a => do
    let (_,hG) ← edge (body.instantiate1 a) (mkApp p a) false
    let (_,hR) ← edge (body.instantiate1 a) (mkApp p a) true
    return (← mkLambdaFVars #[a] hG,← mkLambdaFVars #[a] hR)

private def branchEnv (branch : Expr) : MetaM Env := do
  let ty ← inferType branch
  let .forallE n dom cod bi := ty.consumeMData
    | throwError "Actual original branch not a finite labelled family"
  withLocalDecl n bi dom fun a => do
    let term ← whnf (cod.instantiate1 a)
    let z := term.getAppArgs
    unless term.getAppFn.isConstOf ``NativeDncPrimeBranch && z.size == 13 do
      throwError "Actual central branch type changed"
    return #[(`G,z[5]!),(`PC,← mkLambdaFVars #[a] z[4]!),
      (`jPrime,← mkLambdaFVars #[a] z[7]!),(`rPrime,← mkLambdaFVars #[a] z[8]!),
      (`fY,z[9]!),(`Drel,z[10]!),(`HC,z[11]!),(`branch,branch)]

-- The genuine original numerical theorem has D₀,nV,nH and central nef
-- before its final actual curve binder. The field/tower instances may
-- occur between class data and the final curve; specialize them from the
-- fixed geometric field, never quantify additional numerical premises.

private partial def numericWeights (t p : Expr) (ctx : Array Expr) (count : Nat)
    (go : Expr → MetaM Pair) : MetaM Pair := do
  match t.consumeMData with
  | .forallE n dom body bi =>
    if n.eraseMacroScopes == `C then
      unless count == 4 do
        throwError "Actual same-l numerical input count {count} differs from D₀,nV,nH,central nef"
      let h ← mkLambdaFVars ctx p (usedLetOnly := true) (generalizeNondepLet := false)
      go h
    else if bi.isInstImplicit then
      let x ← synthInstance dom
      numericWeights (body.instantiate1 x) (mkApp p x) ctx count go
    else
      withLocalDecl n bi dom fun x =>
        numericWeights (body.instantiate1 x) (mkApp p x) (ctx.push x) (count+1) go
  | .letE n dom v body nd =>
    withLetDecl n dom v (fun x => numericWeights (body.instantiate1 x) p (ctx.push x) count go) (nondep := nd)
  | _ => throwError "Actual same-l numerical tail stopped before its curve"

private partial def numericField (base : Array Expr) (t p : Expr) (ctx : Array Expr)
    (go : Array Expr → Expr → Expr → MetaM Pair) : MetaM Pair := do
  match t.consumeMData with
  | .forallE n dom b bi =>
    if n.eraseMacroScopes == `D₀ then go ctx t p
    else
      let x ← fieldArg base n.eraseMacroScopes dom bi
      numericField base (b.instantiate1 x) (mkApp p x) ctx go
  | .letE n dom v b nd =>
    withLetDecl n dom v (fun x => do
      let (tOut,pOut) ← numericField base (b.instantiate1 x) p (ctx.push x) go
      closeWith #[x] tOut pOut) (nondep := nd)
  | _ => throwError "Actual fixed-l numerical tail lost its arbitrary real classes"

private def withProjectedPoint (ds : AssemblyDonors) (base _geo ai numericCtx : Array Expr)
    (hPB hDisj hCart hSF hRead hAI hNumeric : Expr) : MetaM Pair := do
  let (projected,projectedTy) ← constAt ds.projected
  let f ← pullbackMap ai
  let P ← lookup ai `TK
  let s ← lookup ai `pTK
  let mF ← lookup ai `mK
  let Q ← lookup ai `QK
  let vals : Env := #[(`R,← lookup base `R₀),(`K,← lookup base `Kη),
    (`P,P),(`f,f),(`s,s),(`H,hPB),(`A,← lookup base `A₀),
    (`mF,mF),(`Q,Q),(`hSF,hSF),(`hDisj,hDisj),(`hRead,hRead),(`hAI,hAI)]
  applyPrefix projectedTy projected (value base vals) #[] fun qTy qPf _ => do
    let (_,h₀) ← edge qTy qPf false
    let (exTy,exPf) ← edge qTy qPf true
    choose exTy exPf `qF fun qF tt pp => do
      let (_,hGF) ← edge tt pp false
      let (tt,pp) ← edge tt pp true
      let (_,hMF) ← edge tt pp false
      let (tt,pp) ← edge tt pp true
      let (_,hF) ← edge tt pp false
      let (_,hDistinctF) ← edge tt pp true
      let (vg,vgTy) ← constAt ds.target
      let branch ← lookup numericCtx `actualSourceBranch
      let bs ← branchEnv branch
      let r ← mkAppM ``actualComp #[f,← lookup base `b]
      let hr ← mkAppM ``actualArrowRefl #[r]
      let vgs : Env := #[(`k₀,← lookup base `S),(`K,← lookup base `Kη),
        (`Y₀,← lookup base `Y₁),(`P,P),(`p₀,← lookup base `π₁),
        (`Hb,← lookup base `H₁),(`r,r),(`s,s),(`f,f),
        (`hr,hr),(`H₀,h₀),(`H,hPB),(`qF,qF),(`hGF,hGF),(`hMF,hMF),
        (`hF,hF),(`hDistinctF,hDistinctF),(`mF,mF),(`hSF,hSF),
        (`hCartF,hCart),(`hNumeric,hNumeric)] ++ bs
      applyPrefix vgTy vg (vgValue base vgs) #[] fun t p _ => do
        checked t
        checked p
        return (t,p)

private def withGeo (ds : AssemblyDonors) (base physical ai numericCtx : Array Expr)
    (hSF hRead hAI hNumeric : Expr) : MetaM Pair := do
  let (g,gTy) ← constAt ``BiranII.NativeOriginalGeometricGenericMarkedClass.actual_native_original_geometric_generic_marked_class
  -- This is the SAME selected physical packet and l. The existing class
  -- theorem supplies the actual Cartesian surface, disjoint marking and
  -- Cartier witness; it does not choose another l or another mark.
  applyPrefix gTy g (originalGeoArg (base ++ physical)) #[] fun t p geo => do
    let (_,hPB) ← edge t p false
    let (t,p) ← edge t p true
    let (t,p) ← edge t p true
    let (t,p) ← edge t p true
    let (_,hDisj) ← edge t p false
    let (t,p) ← edge t p true
    choose t p `sameOriginalGeoIso fun _ t p =>
      choose t p `sameOriginalCartier fun hCart _ _ =>
        withProjectedPoint ds base geo ai numericCtx hPB hDisj hCart hSF hRead hAI hNumeric

private def finishSameL (ds : AssemblyDonors) (base : Array Expr) (t p : Expr) (physical : Array Expr) : MetaM Pair := do
  let (aTy,aPf) ← edge t p false
  let (nTy,nPf) ← edge t p true
  lets aTy aPf #[] fun t p aiBase => do
    let (t,p) ← edge t p true
    let (t,p) ← edge t p true
    choose t p `actualQFrac fun _ t p => do
      let (t,p) ← edge t p true
      let (t,p) ← edge t p true
      applyPrefix t p (fieldArg base) aiBase fun t p ai => do
        let (hRowTy,hRow) ← edge t p false
        let (_,hAI) ← edge t p true
        let (hSF,hRead) ← splitRows hRowTy hRow
        numericField base nTy nPf #[] fun numericCtx t p => do
          -- The field and the branch are fixed here, before D₀ and the
          -- real weights. Do not use an instance local to their telescope
          -- when constructing the very-general receiver.
          let outer ← getLCtx
          let insts ← getLocalInstances
          numericWeights t p #[] 0 fun hNumeric =>
            withLCtx outer insts do
              withGeo ds base physical ai numericCtx hSF hRead hAI hNumeric

/-- Open the checked same-l proof in lockstep with the donor's own type.
The three selected dependencies and the binders retained in the final
statement are unchanged. In particular the physical choices stay shared
let variables while applying the two projections. -/
private partial def openSameLProof (p : Expr) (fuel : Nat) : MetaM Expr := do
  let .const n ls := p.consumeMData | return p
  if fuel == 0 then throwError "Expected a checked same-l proof with a finite prefix"
  let .thmInfo d ← getConstInfo n | throwError "Expected a theorem at {n}"
  openSameLProof (d.value.instantiateLevelParams d.levelParams ls) (fuel-1)

private partial def sameLPrefix (t p : Expr)
    (get : Name → Expr → BinderInfo → MetaM Expr) (ctx : Array Expr)
    (go : Expr → Expr → Array Expr → MetaM Pair) : MetaM Pair := do
  match t.consumeMData, p.consumeMData with
  | .forallE n dom b bi, .lam _ _ v _ =>
    let x ← get n.eraseMacroScopes dom bi
    sameLPrefix (b.instantiate1 x) (v.instantiate1 x) get ctx go
  | .letE n dom v b nd, .letE m u w f flag =>
    if n.eraseMacroScopes == m.eraseMacroScopes then
      withLetDecl n dom v (fun x => do
        let (tOut,pOut) ← sameLPrefix (b.instantiate1 x) (f.instantiate1 x) get (ctx.push x) go
        closeWith #[x] tOut pOut) (nondep := nd)
    else
      withLetDecl m u w (fun x => do
        let (tOut,pOut) ← sameLPrefix t (f.instantiate1 x) get ctx go
        closeWith #[x] tOut pOut) (nondep := flag)
  | _, .letE m u w f flag =>
    withLetDecl m u w (fun x => do
      let (tOut,pOut) ← sameLPrefix t (f.instantiate1 x) get ctx go
      closeWith #[x] tOut pOut) (nondep := flag)
  | .letE n dom v b nd, _ =>
    withLetDecl n dom v (fun x => do
      let (tOut,pOut) ← sameLPrefix (b.instantiate1 x) p get (ctx.push x) go
      closeWith #[x] tOut pOut) (nondep := nd)
  | .forallE n .., _ => throwError "Missing same-l lambda at {n}"
  | a, b =>
    unless a.getAppFn.isConstOf ``And && b.getAppFn.isConstOf ``And.intro do
      throwError "Expected actual same-l pair"
    go a b ctx

private partial def openModel (ds : AssemblyDonors) (t : Expr) (base : Array Expr) : MetaM Pair := do
  match t.consumeMData with
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun x => do
      let (tOut,pOut) ← openModel ds (body.instantiate1 x) (base.push x)
      closeWith #[x] tOut pOut
  | .letE n dom v body nd =>
    withLetDecl n dom v (fun x => do
      let (tOut,pOut) ← openModel ds (body.instantiate1 x) (base.push x)
      closeWith #[x] tOut pOut) (nondep := nd)
  | _ => do
    let (n,nTy) ← constAt ds.sameL
    sameLPrefix nTy (← openSameLProof n 6) (sameLArg base) #[] (finishSameL ds base)

/-- Reconstruct the actual result type from the specified *actual donor* types.
The independent audit calls this with all three independently checked
literal donors, not with the type or proof of the assembled theorem. -/
def buildOriginalSameLGivenModel (ds : AssemblyDonors) : MetaM (List Name × Expr × Expr) := do
  let input ← getConstInfo ``givenModelInputs
  let x := mkConst input.name (input.levelParams.map Level.param)
  let inputTy ← whnf x
  let (ty,pf) ← openModel ds inputTy #[]
  let ty ← instantiateMVars ty
  let pf ← instantiateMVars pf
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
      !pf.hasFVar && !pf.hasLooseBVars && !pf.hasMVar do
    throwError "Actual original same-l countable model VG expression is not closed"
  checked ty
  checked pf
  return (input.levelParams,ty,pf)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
run_cmd do
  let ds : AssemblyDonors := {
    sameL := ``BiranII.OriginalSameLExplicitCentralBranch.actual_original_same_l_explicit_central_branch
    projected := ``BiranII.NativePhysicalProjectedChartGenericPoint.actual_native_physical_projected_chart_generic_point
    target := ``BiranII.NativeSamePhysicalBranchVGDetector.actual_native_same_physical_branch_vg_detector }
  let (levels,ty,pf) ← liftTermElabM <| buildOriginalSameLGivenModel ds
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSameLVeryGeneralNumericFamily.actual_original_same_l_very_general_numeric_family
    levelParams := levels, type := ty, value := pf })

end BiranII.OriginalSameLVeryGeneralNumericFamily
