import EPI.MiddleData.J08184
import EPI.MiddleWitness
import Lean

/-! Extend the exact original J roster certificate by a scalar plane-degree
check. The tactic below extracts the original literal rows and reuses the
already kernel-checked auxiliary proof of verifyAll, WITHOUT recursing into
that proof or recomputing any rank. Only a separate list of scalar inequalities
is decided. The first joint is the resource-bounded pilot. -/
namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false
open Finset

def actualResidualPlaneDegree (r : Row) : ℤ :=
  (r.d:ℤ)-67*(r.a:ℤ)-6*(r.b:ℤ)

def actualDegreeCheck (rs : List Row) : Bool :=
  rs.all (fun r => decide (278 ≤ actualResidualPlaneDegree r))

def ActualDegreeRoster (lo hi n : ℕ) : Prop :=
  lo ≤ hi ∧ ∃ rs : List Row, Roster lo hi rs ∧ rs.length = n ∧
    (∀ r ∈ rs, r.skip = false → valid r = true) ∧
    (∀ r ∈ rs, 278 ≤ actualResidualPlaneDegree r)

theorem degree_done {lo hi n z k t : ℕ} (rs : List Row)
    (p : verifyAll lo hi n z k t rs = true)
    (q : actualDegreeCheck rs = true) : ActualDegreeRoster lo hi n := by
  unfold actualDegreeCheck at q
  simp only [verifyAll,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨r,a,b,_,_,_⟩,u⟩ := p
  refine ⟨a,rs,verify r,b,?_,?_⟩
  · intro x i w
    simpa only [w,Bool.false_or] using List.all_eq_true.mp u x i
  · intro x i
    exact of_decide_eq_true (List.all_eq_true.mp q x i)

theorem ActualDegreeRoster.add {lo mid hi n n' : ℕ}
    (a : ActualDegreeRoster lo mid n) (b : ActualDegreeRoster mid hi n') :
    ActualDegreeRoster lo hi (n+n') := by
  obtain ⟨u,rs,r,h,g,d⟩ := a
  obtain ⟨v,xs,s,h',g',d'⟩ := b
  refine ⟨u.trans v,rs++xs,r.join s u v,?_,?_,?_⟩
  · rw [List.length_append,h,h']
  · intro x e
    exact (List.mem_append.mp e).elim (g x) (g' x)
  · intro x e
    exact (List.mem_append.mp e).elim (d x) (d' x)

theorem ActualDegreeRoster.selected {lo hi n : ℕ}
    (g : ActualDegreeRoster lo hi n) (d m : ℕ)
    (h₀ : 8184 ≤ m) (h : lo ≤ m) (h' : m < hi) (s : EPI.Tail.Strip d m) :
    ∃ r : Row, ∃ L : Fin 3 → ℕ → ℤ, r.d=d ∧ r.m=m ∧
      Witness r L ∧ residualTests r.d r.m r.a r.b ∧
      278 ≤ actualResidualPlaneDegree r := by
  obtain ⟨_,rs,c,_,f,deg⟩ := g
  obtain ⟨r,w,hm,hd⟩ := c.covers d m h h' s
  have v : r.skip = false := by
    by_contra! k
    have q := Row.skipped (c.checked r w).2.2 (Bool.eq_true_of_ne_false k)
    omega
  have p := c.checked r w
  have t := Row.base p.2.2 v
  obtain ⟨L,l⟩ := witness p.2.2 v (f r w v)
  exact ⟨r,L,hd,hm,l,of_decide_eq_true (Bool.and_eq_true_iff.mp t).2,deg r w⟩

open Lean Meta Elab Tactic

/-- Accept only the original Done.add tree and literal done leaves. The
original verification proof must be an imported named theorem, as produced
by decide +kernel; never inline or reduce that proof. -/
private partial def exactOriginalDegreeProof (e : Expr) : MetaM (Expr × Nat) := do
  let e := e.consumeMData
  if e.isAppOfArity ``done 8 then
    let xs := e.getAppArgs
    let rs := xs[6]!
    let cert := xs[7]!.consumeMData
    unless cert.isConst do
      throwError "Original rank proof is not a named cached certificate; refusing to replay it."
    let .thmInfo _ ← getConstInfo cert.constName! |
      throwError "Original rank certificate is not an already accepted theorem."
    let scalarProp ← mkEq (mkApp (mkConst ``actualDegreeCheck) rs) (mkConst ``Bool.true)
    let scalar ← mkDecideProof scalarProp
    return (mkAppN (mkConst ``degree_done) (xs.push scalar),1)
  else if e.isAppOf ``Done.add then
    let xs := e.getAppArgs
    let (l,n) ← exactOriginalDegreeProof xs[xs.size-2]!
    let (r,m) ← exactOriginalDegreeProof xs[xs.size-1]!
    return (← mkAppM ``ActualDegreeRoster.add #[l,r],n+m)
  else if let .const nm _ := e then
    let .thmInfo h ← getConstInfo nm |
      throwError "Expected an original roster theorem, not an executable definition."
    exactOriginalDegreeProof h.value
  else
    throwError "Unexpected original Done expression; refusing alternate row reconstruction."

elab "original_degree_roster " t:term : tactic => do
  let e ← elabTerm t none
  let (p,_) ← exactOriginalDegreeProof e
  closeMainGoal `original_degree_roster p

set_option maxRecDepth 8192 in
theorem actual_middle_degree_first_joint : ActualDegreeRoster 8184 10093 309 := by
  original_degree_roster joint8184

end
end EPI.Tail.Middle.One
