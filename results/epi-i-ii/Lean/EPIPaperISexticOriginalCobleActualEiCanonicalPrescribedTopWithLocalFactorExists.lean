import EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopFromNativeOpen
import Lean.Elab.Command

/-! A genuinely variable single-chart branch, without G or F or a second contact. The strict
native top theorem uses an arbitrary finite physical x/e chart. Retain the denominator proof
from the same true local-factor existence alongside the actual top value. The raw telescope is
the canonical theorem's exact native operand types; all changes of order are checked for free
variables. No extra geometry or scalar premise beyond its actual local factors. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096
universe u

theorem stage18_exists_den_and_top_of_local_factors
    {D : Prop} {R : Type u} (P Q : R → Prop)
    (S T : D → R → Prop) (Z : Prop)
    (hLoc : ∃ hD : D, ∃ a b : R, P a ∧ Q b ∧ S hD a ∧ T hD b)
    (hTop : ∀ hD : D, ∀ a b : R, P a → Q b → S hD a → T hD b → Z) :
    ∃ _hD : D, Z := by
  obtain ⟨hd,a,b,ha,hb,hs,ht⟩ := hLoc
  exact ⟨hd,hTop hd a b ha hb hs ht⟩

open Lean Lean.Meta Lean.Elab.Command

-- Close only the prescribed original variables, in the given order.
-- This does not request Meta conversion of dependent geometric types.
private def stage18CloseRaw (lam : Bool) (xs : Array Expr) (body : Expr) : MetaM Expr := do
  let mut ret := body
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    let z := ret.abstract #[x]
    ret := if lam then .lam d.userName d.type z d.binderInfo
      else .forallE d.userName d.type z d.binderInfo
  pure ret

run_cmd
  liftTermElabM do
    let held ← getConstInfo ``original_coble_actual_Ei_canonical_prescribed_top_from_native_finite_open_and_local_factors
    forallTelescope held.type fun xs target => do
      unless xs.size == 26 do throwError "expected full original 26-binder canonical top"
      let names : Array Name := #[`i,`d,`t,`b,`x,`hx,`hu,`e,`he,`r,`ha,`hb,`hD,`rad,`slope,`m,`c,`hc,`hr,`hw,`hRad,`hSlope]
      for j in [:names.size] do
        let d ← xs[j+4]!.fvarId!.getDecl
        unless d.userName == names[j]! do
          throwError "native canonical top telescope changed at {j+4}"
      let hD := xs[16]!
      let rad := xs[17]!
      let slope := xs[18]!
      let hr := xs[22]!
      let hw := xs[23]!
      let hRad := xs[24]!
      let hSlope := xs[25]!
      let D ← inferType hD
      let R ← inferType rad
      unless R == (← inferType slope) do throwError "different local unit types"
      let .sort (.succ lv) ← inferType R | throwError "unexpected original local unit universe"
      let P ← inferType hr
      let Q ← inferType hw
      let S ← inferType hRad
      let T ← inferType hSlope
      let pp ← stage18CloseRaw true #[rad] P
      let qq ← stage18CloseRaw true #[slope] Q
      let ss ← stage18CloseRaw true #[hD,rad] S
      let tt ← stage18CloseRaw true #[hD,slope] T
      let ands := mkApp2 (mkConst ``And) P (mkApp2 (mkConst ``And) Q (mkApp2 (mkConst ``And) S T))
      let locSlope := mkApp2 (mkConst ``Exists [.succ lv]) R (← stage18CloseRaw true #[slope] ands)
      let locRad := mkApp2 (mkConst ``Exists [.succ lv]) R (← stage18CloseRaw true #[rad] locSlope)
      let loc := mkApp2 (mkConst ``Exists [.zero]) D (← stage18CloseRaw true #[hD] locRad)
      let result := mkApp2 (mkConst ``Exists [.zero]) D (← stage18CloseRaw true #[hD] target)
      let raw := mkAppN (mkConst ``original_coble_actual_Ei_canonical_prescribed_top_from_native_finite_open_and_local_factors
        (held.levelParams.map Level.param)) xs
      let top ← stage18CloseRaw true #[hD,rad,slope,hr,hw,hRad,hSlope] raw
      withLocalDecl `hLoc .default loc fun hLoc => do
        let core := mkAppN (mkConst ``stage18_exists_den_and_top_of_local_factors [lv])
          #[D,R,pp,qq,ss,tt,target,hLoc,top]
        let outer := xs.extract 0 16 ++ xs.extract 19 22 ++ #[hLoc]
        let ty ← stage18CloseRaw false outer result
        let pf ← stage18CloseRaw true outer core
        unless !ty.hasFVar && !pf.hasFVar && !ty.hasLooseBVars && !pf.hasLooseBVars do
          throwError "native top reordering left a dependent operand free"
        Lean.addDecl (.thmDecl {
          name := `EPIPaperISexticProj.E0AlgebraicSpecialization.original_coble_actual_Ei_canonical_prescribed_top_with_local_factor_exists,
          levelParams := held.levelParams, type := ty, value := pf
        })

end EPIPaperISexticProj.E0AlgebraicSpecialization
