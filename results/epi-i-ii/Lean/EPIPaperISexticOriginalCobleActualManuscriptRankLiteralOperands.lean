import EPIPaperISexticOriginalCobleActualManuscriptRankLiteralCore
import Lean.Elab.Command
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.CobleNamedRankLiteralScope
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox EPI.ProductTwistLaurentBounds
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-! Independent definitions of the named isomorphism, pair condition and
conclusion used to check the rank statement by definitional equality. -/
abbrev NamedIso (d t h : ℕ) :=
  nativeLinearHomModuleSheaf ((AW K).obj (A K t)) ((AW K).obj (B K d)) ≅
      originalCobleWNamedBidegreeLine K (v K) (z K) h (d/6)

abbrev PairCondition (d t h p w : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=d/6+20*h) : Prop :=
  ∀ (m : H K d t) (f : OriginalCobleOldWeightedPolynomialSpace K h (d/6) t),
      f.val = originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t) ((AW K).map m) →
      originalCobleOppositeManuscriptPairRowsLinear K h p t w u₀
        (originalCobleActualInverseWeightedSpaceLinear K h (d/6) p t u₀ ht hN f).val = 0

abbrev Conclusion (d t h p w : ℕ) (u₀ : ℤ) : Prop :=
    letI := originalCobleExtendingGenericFractionModule K (v K) d (d/6) t
    FiniteDimensional (FractionRing (PowerSeries K)) (G K d t) ∧
      Module.finrank (FractionRing (PowerSeries K)) (G K d t) ≤
        Module.finrank K (LinearMap.ker (originalCobleManuscriptConstraintLinear K h p t w u₀))

end EPIPaperISexticProj.E0AlgebraicSpecialization.CobleNamedRankLiteralScope

open Lean Lean.Meta Lean.Elab.Command
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 4096

private def literalRankPeel : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .forallE _ _ b _ => literalRankPeel n b
  | _+1, _ => none

structure ActualNamedRankLiteralOperandSpec where
  name : Name
  levelNames : List Name
  type : Expr
  value : Expr

/-- A kernel Eq declaration for ONE independently elaborated literal operand.
The kernel checks the actual expected two sides, not merely syntax shape. -/
def actualNamedRankLiteralOperandSpec (k : Nat) :
    Lean.Elab.Term.TermElabM ActualNamedRankLiteralOperandSpec := do
  let (n, a, b, leaf) := match k with
    | 0 => (7, ``CobleNamedRankScope.NamedIso, ``CobleNamedRankLiteralScope.NamedIso,
        "actual_named_rank_literal_iso_type_eq")
    | 1 => (12, ``CobleNamedRankScope.PairCondition, ``CobleNamedRankLiteralScope.PairCondition,
        "actual_named_rank_literal_pair_prop_eq")
    | _ => (10, ``CobleNamedRankScope.Conclusion, ``CobleNamedRankLiteralScope.Conclusion,
        "actual_named_rank_literal_conclusion_prop_eq")
  let ca ← getConstInfo a
  let cb ← getConstInfo b
  let us := cb.levelParams.map Level.param
  unless ca.levelParams.length == us.length do
    throwError "different literal and checked operand universes"
  let tel := cb.type
  let some (.sort l) := literalRankPeel n tel
    | throwError "wrong literal operand telescope or result sort"
  let args := (List.range n).reverse.toArray.map mkBVar
  let lhs := mkAppN (mkConst a us) args
  let rhs := mkAppN (mkConst b us) args
  let sort := Expr.sort l
  let prop := mkApp3 (mkConst ``Eq [Level.succ l]) sort lhs rhs
  let proof := mkApp2 (mkConst ``Eq.refl [Level.succ l]) sort lhs
  let some t := actualRawRangeCloseAs false n tel prop
    | throwError "literal operand proposition telescope"
  let some v := actualRawRangeCloseAs true n tel proof
    | throwError "literal operand proof telescope"
  return {
    name := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization leaf, levelNames := cb.levelParams,
    type := t, value := v }

def admitActualNamedRankLiteralOperand (k : Nat) : Lean.Elab.Term.TermElabM Unit := do
  let d ← actualNamedRankLiteralOperandSpec k
  Lean.addDecl (.thmDecl {
    name := d.name,
    levelParams := d.levelNames, type := d.type, value := d.value
  })

def auditActualNamedRankLiteralOperand (k : Nat) : Lean.Elab.Term.TermElabM Unit := do
  let d ← actualNamedRankLiteralOperandSpec k
  let i ← getConstInfo d.name
  unless i.type == d.type && i.levelParams == d.levelNames do
    throwError "wrong exact independent literal operand equality telescope"
  Lean.addDecl (.thmDecl {
    name := Name.str `EPIPaperISexticProj.E0AlgebraicSpecialization ("literal_" ++ d.name.getString!),
    levelParams := d.levelNames, type := d.type,
    value := mkConst d.name (d.levelNames.map Level.param) })

run_cmd
  liftTermElabM do
    for k in [0,1,2] do
      discard <| actualNamedRankLiteralOperandSpec k

end EPIPaperISexticProj.E0AlgebraicSpecialization
