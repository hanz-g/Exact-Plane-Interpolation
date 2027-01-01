import BiranIIPhysicalChosenResidueFullEuler
import BiranIIOriginalSecondSelectedCentralFixedResiduePlaneSignedHigherZero
import BiranIIOriginalSelectedPlaneHomogeneousSections
import BiranIINativePolynomialProjectiveNegativeSections
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Exact literal Fin3 original physical chosen α/vE, signed twisting
line D ≥ -2. Actual plane H0/H1 finiteness and all higher zero remove
the original base finite and higher-zero premises. Preserve the full
same original physical chart inputs and horizontal marked correction.
This is all-cutoff central Euler, not proper-flat Euler constancy. -/
namespace BiranII.PhysicalChosenResiduePlaneSignedFullEuler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.NativeFiniteUnionComponentCohomology
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.PhysicalChosenResidueFullEuler
open BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHOneDimension
open BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHigherZero
open EPIShared.NativeOriginalSignedPlaneHigherZero
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'
attribute [local instance] nativeClosedIdealActualGround MvPolynomial.gradedAlgebra

open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.OriginalSelectedPlaneHomogeneousSections
open BiranII.NativePolynomialProjectiveNegativeSections

theorem actual_signed_plane_proper (k : Type u) [Field k] :
    IsProper (signedPlaneProjection k) :=
  original_projective_plane_to_coefficient_isProper k

/-- The actual signed polynomial twist has finite global sections.
    Positive degree is the real homogeneous piece; negative degree
    uses the checked vanishing theorem, not a dimension convention. -/
theorem actual_signed_plane_base_HZero_finite (k : Type u) [Field k] (D : ℤ) :
    let _ : (signedPlaneScheme k).Over (Spec (CommRingCat.of k)) := ⟨signedPlaneProjection k⟩
    Module.Finite k Γ(signedPlaneLine k D,⊤) := by
  let _ : (signedPlaneScheme k).Over (Spec (CommRingCat.of k)) := ⟨signedPlaneProjection k⟩
  by_cases h : 0 ≤ D
  · let n := D.toNat
    have hn : (n : ℤ) = D := Int.toNat_of_nonneg h
    let _ : Module.Finite k (planeGrading k n) :=
      Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) k n)
    have hFin : Module.Finite k Γ(signedPlaneLine k (n : ℤ),⊤) :=
      Module.Finite.equiv (actualOriginalFin3HomogeneousGroundSections k n)
    exact hn ▸ hFin
  · let _ : Subsingleton Γ(signedPlaneLine k D,⊤) := ⟨fun x y =>
      (actual_native_polynomial_projective_negative_sections (σ := Fin 3) k D
        (lt_of_not_ge h) x).trans
          (actual_native_polynomial_projective_negative_sections (σ := Fin 3) k D
            (lt_of_not_ge h) y).symm⟩
    exact Module.Finite.of_finite

def ChosenPhysicalSignedPlaneFullEuler
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ Spec (CommRingCat.of k))
    (Mcentral : X.Modules) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  (∀ d : ℕ, Subsingleton (Cohomology Mcentral (d+2))) ∧
    (∀ d : ℕ, Subsingleton (Cohomology D₀ (d+2))) ∧
    (∀ q : ℕ, Module.Finite k (Cohomology Mcentral q)) ∧
    (∀ q : ℕ, Module.Finite k (Cohomology D₀ q)) ∧
    ∀ N : ℕ,
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology Mcentral q) : ℤ)) =
        (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)) -
        (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ)

theorem actual_native_signed_plane_full_euler
    (k : Type u) [Field k] (D : ℤ) (hD : -2 ≤ D)
    {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k)) (Mcentral : X.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ)
    (h : ChosenPhysicalFullEulerIfHigherZero k rX (signedPlaneProjection k)
      Mcentral (signedPlaneLine k D) sH nH) :
    ChosenPhysicalSignedPlaneFullEuler k rX (signedPlaneProjection k)
      Mcentral (signedPlaneLine k D) sH nH := by
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : (signedPlaneScheme k).Over (Spec (CommRingCat.of k)) := ⟨signedPlaneProjection k⟩
  have hHigher : ∀ d : ℕ, Subsingleton (Cohomology (signedPlaneLine k D) (d+2)) :=
    actual_original_signed_plane_higher_zero k D hD
  exact ⟨fun d => (h.1 d).mpr (hHigher d),hHigher,h.2 hHigher⟩

end

open Lean Lean.Meta Lean.Elab Command
open BiranII.PhysicalCornerLocalContinuationSchema
set_option autoImplicit false

/-- Exact native specialization of the already independently checked
chosen physical continuation: replace ONLY the actual base scheme,
projection, base properties, line, frames and base cohomology finiteness.
Keep every other original actual input (in particular α/vE, marking,
horizontal weights, chosen family and all physical chart data). -/
private structure SignedPlaneOperands where
  k : Expr
  field : Expr
  degree : Expr
  range : Expr
  plane : Expr
  projection : Expr
  line : Expr
  proper : Expr
  separated : Expr
  integral : Expr
  frames : Expr
  finiteZero : Expr
  finiteOne : Expr

private def actualOriginalBaseField (keep : Array Expr) (k : Expr) : MetaM Expr := do
  let mut fields : Array Expr := #[]
  for x in keep do
    let d ← x.fvarId!.getDecl
    let ty := d.type.consumeMData
    if ty.isAppOfArity ``Field 1 && ty.getAppArgs[0]! == k then
      fields := fields.push x
  unless fields.size == 1 do
    throwError "Expected exactly one original physical Field k binder before Y, found {fields.size}"
  let f := fields[0]!
  unless ← isDefEq (← inferType f) (mkApp (mkConst ``Field [Level.param `u]) k) do
    throwError "Original physical field operand is not Field k"
  return f

private def makeSignedPlaneOperands
    (k f degree hRange : Expr) (defs : Array Expr) : MetaM SignedPlaneOperands := do
  let lv := [Level.param `u]
  return {
    k := k, field := f, degree := degree, range := hRange
    plane := defs[0]!.beta #[k,f]
    projection := defs[1]!.beta #[k,f]
    line := defs[2]!.beta #[k,f,degree]
    proper := mkAppN (mkConst ``actual_signed_plane_proper lv) #[k,f]
    separated := mkAppN (mkConst ``signedPlaneSeparated lv) #[k,f]
    integral := mkAppN (mkConst ``signedPlaneIntegral lv) #[k,f]
    frames := mkAppN (mkConst ``signedPlaneLineFrames lv) #[k,f,degree]
    finiteZero := mkAppN (mkConst ``actual_signed_plane_base_HZero_finite lv) #[k,f,degree]
    finiteOne := mkAppN (mkConst ``signedPlaneBaseHOneFinite lv) #[k,f,degree] }

private def replacedOperand (ops : SignedPlaneOperands) (n : Name) (dom : Expr) :
    Option (Name × Expr) :=
  let n := n.eraseMacroScopes
  if n == `π then some (`π,ops.projection)
  else if n == `hY then some (`hY,ops.proper)
  else if n == `D₀ then some (`D₀,ops.line)
  else if n == `hD₀ then some (`hD₀,ops.frames)
  else if n == `_hFinite then some (`_hFinite,ops.finiteZero)
  else if n == `hBase then some (`hBase,ops.finiteOne)
  else if dom.consumeMData.getAppFn.isConstOf ``AlgebraicGeometry.IsSeparated &&
      dom.consumeMData.getAppArgs.back? == some ops.projection then
    some (`baseSeparated,ops.separated)
  else if dom.consumeMData.getAppFn.isConstOf ``AlgebraicGeometry.IsIntegral &&
      dom.consumeMData.getAppArgs.back? == some ops.plane then
    some (`baseIntegral,ops.integral)
  else none

private def expectedReplacements : Array Name :=
  #[`Y,`π,`baseSeparated,`baseIntegral,`hY,`D₀,`hD₀,`_hFinite,`hBase]

private partial def withSignedPlaneTelescope
    (defs : Array Expr) (ty : Expr) (keep applied : Array Expr)
    (opts : Option SignedPlaneOperands) (replaced : Array Name) (tailName : Name)
    (finish : Array Expr → Array Expr → Array Expr → Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  match ty.consumeMData with
  | .letE n dom val body nd =>
      withLetDecl n dom val (fun x => withSignedPlaneTelescope defs
        (body.instantiate1 x) (keep.push x) applied opts replaced tailName finish) (nondep := nd)
  | .forallE n dom body bi =>
      if n.eraseMacroScopes == `Y && opts.isNone then
        let k ← physicalLocalLookup keep `k
        let f ← actualOriginalBaseField keep k
        withLocalDeclD `D (mkConst ``Int) fun D => do
          let hDom := defs[3]!.beta #[D]
          withLocalDeclD `hD hDom fun hD => do
            let ops ← makeSignedPlaneOperands k f D hD defs
            withSignedPlaneTelescope defs (body.instantiate1 ops.plane)
              (keep ++ #[D,hD]) (applied.push ops.plane) (some ops) (replaced.push `Y) tailName finish
      else
        if let some ops := opts then
          if let some (nm,a) := replacedOperand ops n dom then
            unless !replaced.contains nm do throwError "Duplicate native base replacement {nm}"
            return ← withSignedPlaneTelescope defs (body.instantiate1 a)
              keep (applied.push a) opts (replaced.push nm) tailName finish
        withLocalDecl n bi dom fun x =>
          withSignedPlaneTelescope defs (body.instantiate1 x) (keep.push x)
            (applied.push x) opts replaced tailName finish
  | t =>
      let some ops := opts | throwError "Missing actual coordinate plane specialization"
      unless replaced.size == expectedReplacements.size &&
          expectedReplacements.all (fun n => replaced.contains n) do
        throwError "Original physical base operands differ: {replaced}"
      unless t.isAppOfArity tailName 12 do
        throwError "Unexpected complete original chosen full Euler tail: {t.getAppFn.constName?} arity {t.getAppArgs.size}"
      finish keep applied t.getAppArgs ops.degree ops.range

def withExactOriginalChosenSignedPlane (ty : Expr) (tailName : Name)
    (finish : Array Expr → Array Expr → Array Expr → Expr → Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  let .defnInfo y ← getConstInfo ``signedPlaneScheme
    | throwError "Expected actual coordinate plane definition"
  let .defnInfo pi ← getConstInfo ``signedPlaneProjection
    | throwError "Expected actual coordinate plane projection definition"
  let .defnInfo line ← getConstInfo ``signedPlaneLine
    | throwError "Expected actual signed coordinate plane twisting line definition"
  let .defnInfo hd ← getConstInfo ``signedHigherDegreeRange
    | throwError "Expected actual signed degree range"
  unless y.levelParams == [`u] && pi.levelParams == [`u] &&
      line.levelParams == [`u] && hd.levelParams.isEmpty do
    throwError "Unexpected checked signed plane operand definitions"
  withSignedPlaneTelescope #[y.value,pi.value,line.value,hd.value] ty #[] #[] none #[] tailName finish

set_option maxRecDepth 4096 in
run_cmd do
  let held := ``BiranII.PhysicalChosenResidueFullEuler.actual_original_physical_chosen_residue_full_euler_if_base_higher_zero
  let c ← getConstInfo held
  let a ← getConstInfo ``actual_native_signed_plane_full_euler
  let r ← getConstInfo ``ChosenPhysicalSignedPlaneFullEuler
  let (ty,p) ← liftTermElabM <| withExactOriginalChosenSignedPlane c.type
    ``BiranII.PhysicalChosenResidueFullEuler.ChosenPhysicalFullEulerIfHigherZero fun keep args t degree hD => do
      let h := mkAppN (mkConst held (c.levelParams.map Level.param)) args
      let result := mkAppN (mkConst ``ChosenPhysicalSignedPlaneFullEuler (r.levelParams.map Level.param)) t
      let proof := mkAppN (mkConst ``actual_native_signed_plane_full_euler (a.levelParams.map Level.param))
        #[t[0]!,t[1]!,degree,hD,t[2]!,t[4]!,t[6]!,t[8]!,t[9]!,t[10]!,t[11]!,h]
      return (← mkForallFVars keep result (generalizeNondepLet := false),
        ← mkLambdaFVars keep proof (generalizeNondepLet := false))
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
      !p.hasFVar && !p.hasLooseBVars && !p.hasMVar do
    throwError "Exact original chosen signed plane full Euler proposition/proof not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalChosenResiduePlaneSignedFullEuler.actual_original_physical_chosen_residue_plane_signed_full_euler
    levelParams := c.levelParams, type := ty, value := p })

end BiranII.PhysicalChosenResiduePlaneSignedFullEuler
