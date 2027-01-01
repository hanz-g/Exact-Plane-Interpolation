import BiranIIPhysicalChosenResidueTruncatedEuler
import BiranIIOriginalSecondSelectedCentralFixedResidueHigherZeroIff
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! The actual chosen original physical central scheme, same α/vE,
same original horizontal marking and same base D₀. All higher
cohomology vanishes iff the original base higher cohomology vanishes.
If the latter vanishes, all degrees are finite and every cohomological
alternating sum cutoff >= 2 equals base minus the original horizontal
jet lengths. No proper-flat Euler constancy or generic statement. -/
namespace BiranII.PhysicalChosenResidueFullEuler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.NativeFiniteUnionComponentCohomology
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.PhysicalChosenResidueTruncatedEuler BiranII.PhysicalChosenResidueTotalHOneDefect
open BiranII.OriginalCentralHigherZeroIff
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'
attribute [local instance] nativeClosedIdealActualGround

def nativeCohomologyEulerBelow (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] (M : X.Modules) (N : ℕ) : ℤ :=
  ∑ q ∈ Finset.range N, (-1 : ℤ)^q * (Module.finrank k (Cohomology M q) : ℤ)

private theorem nativeEulerBelow_eq_zero_one_of_higher_zero
    (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] (M : X.Modules)
    (hHigher : ∀ d : ℕ, Subsingleton (Cohomology M (d+2))) (N : ℕ) :
    nativeCohomologyEulerBelow k M (N+2) =
      (Module.finrank k (Cohomology M 0) : ℤ) -
        (Module.finrank k (Cohomology M 1) : ℤ) := by
  induction N with
  | zero =>
      simp [nativeCohomologyEulerBelow, Finset.sum_range_succ, sub_eq_add_neg]
  | succ N ih =>
      let _ : Subsingleton (Cohomology M (N+2)) := hHigher N
      have hz : Module.finrank k (Cohomology M (N+2)) = 0 :=
        Module.finrank_zero_of_subsingleton
      change nativeCohomologyEulerBelow k M ((N+2)+1) = _
      unfold nativeCohomologyEulerBelow at ih ⊢
      rw [Finset.sum_range_succ, hz]
      simpa only [Int.natCast_zero, mul_zero, add_zero] using ih

private theorem nativeCohomologyFiniteAll_of_higher_zero
    (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] (M : X.Modules)
    (h0 : Module.Finite k (Cohomology M 0))
    (h1 : Module.Finite k (Cohomology M 1))
    (hHigher : ∀ d : ℕ, Subsingleton (Cohomology M (d+2))) :
    ∀ q : ℕ, Module.Finite k (Cohomology M q) := by
  intro q
  cases q with
  | zero => exact h0
  | succ q =>
      cases q with
      | zero => exact h1
      | succ q =>
          let _ : Subsingleton (Cohomology M (q+2)) := hHigher q
          exact Module.Finite.of_finite

def ChosenPhysicalFullEulerIfHigherZero
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ Spec (CommRingCat.of k))
    (Mcentral : X.Modules) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  (∀ d : ℕ, Subsingleton (Cohomology Mcentral (d+2)) ↔
     Subsingleton (Cohomology D₀ (d+2))) ∧
    ((∀ d : ℕ, Subsingleton (Cohomology D₀ (d+2))) →
      (∀ q : ℕ, Module.Finite k (Cohomology Mcentral q)) ∧
      (∀ q : ℕ, Module.Finite k (Cohomology D₀ q)) ∧
      ∀ N : ℕ,
        (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology Mcentral q) : ℤ)) =
          (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)) -
          (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ))

theorem actual_native_full_euler_if_base_higher_zero
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ Spec (CommRingCat.of k))
    (Mcentral : X.Modules) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ)
    (hFinite : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      Module.Finite k Γ(D₀,⊤))
    (hBase : ChosenBaseHOneFinite k π D₀)
    (hTrunc : ChosenPhysicalTruncatedEuler k rX π Mcentral D₀ sH nH)
    (hIff : CentralHigherZeroIff Mcentral D₀) :
    ChosenPhysicalFullEulerIfHigherZero k rX π Mcentral D₀ sH nH := by
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : Module.Finite k Γ(D₀,⊤) := hFinite
  have hB0 : Module.Finite k (Cohomology D₀ 0) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k Y D₀).symm
  obtain ⟨hM0,hM1,hEq⟩ := hTrunc
  refine ⟨hIff,?_⟩
  intro hHigher
  have hM : ∀ d : ℕ, Subsingleton (Cohomology Mcentral (d+2)) :=
    fun d => (hIff d).mpr (hHigher d)
  refine ⟨nativeCohomologyFiniteAll_of_higher_zero k Mcentral hM0 hM1 hM,
    nativeCohomologyFiniteAll_of_higher_zero k D₀ hB0 hBase hHigher,?_⟩
  intro N
  change nativeCohomologyEulerBelow k Mcentral (N+2) =
    nativeCohomologyEulerBelow k D₀ (N+2) -
      (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ)
  rw [nativeEulerBelow_eq_zero_one_of_higher_zero k Mcentral hM,
    nativeEulerBelow_eq_zero_one_of_higher_zero k D₀ hHigher]
  exact hEq

end

open Lean Lean.Meta Lean.Elab Command
open BiranII.PhysicalCornerLocalContinuationSchema
open BiranII.PhysicalCornerLocalContinuationChosenLiftSchema
set_option autoImplicit false

private def look (xs : Array Expr) (overrides : Array (Name × Expr)) (n : Name) : MetaM Expr := do
  let n := n.eraseMacroScopes
  if let some q := overrides.find? (fun q => q.1 == n) then return q.2
  match n with
  | `R => inferType (← physicalLocalLookup xs `t)
  | `r => mkAppM ``CommRingCat.Hom.hom #[← physicalLocalLookup xs `r]
  | `coords0 => physicalLocalLookup xs `coord
  | `hKer0 => physicalLocalLookup xs `hKer
  | `hEtale0 => physicalLocalLookup xs `hCoord
  | `hEtale => physicalLocalLookup xs `hCoord
  | m => physicalLocalLookup xs m

private def andTyped (ty proof : Expr) : MetaM ((Expr × Expr) × (Expr × Expr)) := do
  let t ← whnf ty
  unless t.isAppOfArity ``And 2 do throwError "Expected exact actual conjunction"
  let a := t.getAppArgs
  return ((a[0]!,mkAppN (mkConst ``And.left) #[a[0]!,a[1]!,proof]),
    (a[1]!,mkAppN (mkConst ``And.right) #[a[0]!,a[1]!,proof]))

private def andParts (p : Expr) : MetaM (Expr × Expr) := do
  let (a,b) ← andTyped (← inferType p) p
  return (a.2,b.2)

private def coordinateWitnesses (xs : Array Expr) (dom : Expr) : MetaM Expr := do
  forallTelescopeReducing dom fun is raw => do
    let t ← whnf raw
    unless is.size == 1 && t.isAppOfArity ``Exists 2 do
      throwError "Expected original coordinate existence per label"
    let a := t.getAppArgs
    let i := is[0]!
    let c := mkApp (← physicalLocalLookup xs `coord) i
    let p ← whnf (a[1]!.beta #[c])
    unless p.isAppOfArity ``And 2 do throwError "Expected original coordinate kernel/etale pair"
    let pp := p.getAppArgs
    let hk := mkApp (← physicalLocalLookup xs `hKer) i
    let he := mkApp (← physicalLocalLookup xs `hCoord) i
    let hp := mkAppN (mkConst ``And.intro) #[pp[0]!,pp[1]!,hk,he]
    let proof := mkAppN (mkConst ``Exists.intro t.getAppFn.constLevels!) #[a[0]!,a[1]!,c,hp]
    mkLambdaFVars is proof

private def allSelected (xs : Array Expr) : MetaM Expr := do
  let sv ← physicalLocalLookup xs `sV
  let d ← sv.fvarId!.getDecl
  let some oldValue := d.value? true | throwError "Expected exact original selected vertical univ let"
  let u := oldValue.consumeMData
  unless u.isAppOfArity ``Finset.univ 2 do
    throwError "Original physical selected vertical roster is not its literal univ"
  let args := u.getAppArgs
  withLocalDeclD `i args[0]! fun i => do
    let p := mkAppN (mkConst ``Finset.mem_univ u.getAppFn.constLevels!) #[args[0]!,args[1]!,i]
    mkLambdaFVars #[i] p

/-- Only the contiguous original explicit outer forall arguments:
    the long native let telescope is never re-elaborated as syntax.
    Tail actual proof operands below are fixed by each already checked
    original provider. -/
private def outerApp (nm : Name) (xs : Array Expr)
    (overrides : Array (Name × Expr) := #[]) : MetaM Expr := do
  let ci ← getConstInfo nm
  let con := mkConst nm (ci.levelParams.map Level.param)
  let mut t ← inferType con
  let mut args : Array Expr := #[]
  while t.consumeMData.isForall do
    let .forallE n dom body bi := t.consumeMData | throwError "Expected actual outer forall"
    let arg ←
      if n.eraseMacroScopes == `hCoordinates then coordinateWitnesses xs dom
      else if bi == .instImplicit then synthInstance dom
      else look xs overrides n
    args := args.push arg
    t := body.instantiate1 arg
  return mkAppN con args

private def baseOverrides (xs : Array Expr) : MetaM (Array (Name × Expr)) := do
  return #[(`X,← physicalLocalLookup xs `Zk),(`rX,← physicalLocalLookup xs `rZ),
    (`I,← physicalLocalLookup xs `Isel),(`J,← physicalLocalLookup xs `Jsel)]

private def sameChosenHigherIff (xs : Array Expr) : MetaM Expr := do
  let hAll ← allSelected xs
  let chart ← outerApp ``BiranII.OriginalPhysicalFamilyOwnChartFields.actual_original_physical_family_own_chart_fields xs
  let chart := mkAppN chart #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
    ← physicalLocalLookup xs `hEach]
  let (hGraph,hRegCut) ← andParts chart
  let (hReg,hCut) ← andParts hRegCut
  let a ← outerApp
    ``BiranII.OriginalSecondSelectedCentralFixedResidueHigherZeroIff.actual_original_second_selected_central_higher_zero_iff_on_residue
    xs #[ (`hPoint,← physicalLocalLookup xs `hPointE),(`hAll,hAll)]
  return mkAppN a #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
    ← physicalLocalLookup xs `hForeign,hGraph,hReg,hCut,← physicalLocalLookup xs `α,
    ← physicalLocalLookup xs `hα,← physicalLocalLookup xs `hPoint]

private def actualFullEulerProof (xs : Array Expr) (vE hvE hSelected hBase : Expr) : MetaM Expr := do
  let hIff ← sameChosenHigherIff xs
  let nm := ``BiranII.PhysicalChosenResidueTruncatedEuler.actual_original_physical_chosen_residue_truncated_euler
  let c ← getConstInfo nm
  let mut args : Array Expr := #[]
  for x in xs ++ #[vE,hvE,hSelected,hBase] do
    unless (← x.fvarId!.getDecl).isLet true do args := args.push x
  let hTrunc := mkAppN (mkConst nm (c.levelParams.map Level.param)) args
  let over ← baseOverrides xs
  outerApp ``actual_native_full_euler_if_base_higher_zero xs
    (over ++ #[ (`hFinite,← physicalLocalLookup xs `_hFinite),(`hBase,hBase),(`hTrunc,hTrunc),(`hIff,hIff)])

set_option maxRecDepth 4096 in
run_cmd do
  let schema := ``BiranII.PhysicalCornerLocalContinuationChosenLiftSchema.actual_physical_corner_local_continuation_chosen_lift_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact checked chosen original continuation statement"
  let statement ← IO.mkRef (none : Option Expr)
  let proof ← liftTermElabM <| withExactChosenPhysicalContinuation fun xs _ vE hvE hSelected _raw => do
    let hb ← outerApp ``ChosenBaseHOneFinite xs
    withLocalDeclD `hBase hb fun hBase => do
      let t ← outerApp ``ChosenPhysicalFullEulerIfHigherZero xs (← baseOverrides xs)
      let all := xs ++ #[vE,hvE,hSelected,hBase]
      let ty ← mkForallFVars all t (generalizeNondepLet := false)
      statement.set (some ty)
      let p ← actualFullEulerProof xs vE hvE hSelected hBase
      let p ← instantiateMVars p
      if p.hasMVar then throwError "Unexpected metavariable in exact chosen full Euler proof"
      mkLambdaFVars all p (generalizeNondepLet := false)
  let some ty ← statement.get | throwError "Missing exact chosen full Euler statement"
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
      !proof.hasFVar && !proof.hasLooseBVars && !proof.hasMVar do
    throwError "Exact chosen full Euler statement/proof not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalChosenResidueFullEuler.actual_original_physical_chosen_residue_full_euler_if_base_higher_zero
    levelParams := d.levelParams, type := ty, value := proof })

end BiranII.PhysicalChosenResidueFullEuler
