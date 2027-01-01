import EPI.MiddleSharp
import Lean

/-! I, Proposition 12.2. Keep the exponent, the two fast ranks and both residual tests on a single certified row. -/

namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false
open Finset
variable {lo mid hi n z k t n' z' k' t' : ℕ}

section
/-! The slow exponent on the small end of the original sorted comparison table. -/
/-- The original simultaneous table, retaining an extra bound on the
slow exponent for each non-skipped row of its very first block. -/
def WithExponent (lo hi n z : ℕ) : Prop :=
  lo ≤ hi ∧ ∃ rs : List Row, Roster lo hi rs ∧ rs.length = n ∧ rs.countP Row.skip = z ∧
    ∀ r ∈ rs, r.skip = false → valid r = true ∧ 5 ≤ 19*(r.m:ℤ)-6*r.d

theorem exponent_from_strip {d m : ℕ} (h : 189 ≤ m) (s : EPI.Tail.Strip d m) :
    5 ≤ 19*(m:ℤ)-6*d := by
  by_contra! x
  have hm : (189:ℤ) ≤ m := by exact_mod_cast h
  have hp : 0 ≤ 6*((d:ℤ)+3)-(19*(m:ℤ)+14) := by omega
  have hq : 0 ≤ 6*((d:ℤ)+3)+(19*(m:ℤ)+14) := by omega
  have t := mul_nonneg hp hq
  have v := mul_nonneg (show 0 ≤ (m:ℤ)-189 by omega) (show 0 ≤ (m:ℤ) by omega)
  nlinarith only [t,v,s.2.2.2,hm]

theorem Done.withExponent (a : Done lo hi n z k t) (g : 189 ≤ lo) :
    WithExponent lo hi n z := by
  obtain ⟨p,rs,r,h,i,_,_,f⟩ := a
  refine ⟨p,rs,r,h,i,fun x u e => ⟨f x u e,exponent_from_strip ?_ (Row.strip (r.checked x u).2.2)⟩⟩
  exact g.trans (r.checked x u).1

theorem WithExponent.add (a : WithExponent lo mid n z) (b : WithExponent mid hi n' z') :
    WithExponent lo hi (n+n') (z+z') := by
  obtain ⟨u,rs,r,h,i,g⟩ := a
  obtain ⟨v,xs,s,h',i',f⟩ := b
  refine ⟨u.trans v,rs++xs,r.join s u v,?_,?_,fun x e => ?_⟩
  · rw [List.length_append,h,h']
  · rw [List.countP_append,i,i']
  exact (List.mem_append.mp e).elim (g x) (f x)

def exponentCheck (rs : List Row) : Bool :=
  rs.all (fun r => r.skip || decide (5 ≤ 19*(r.m:ℤ)-6*r.d))

theorem checked_exponent (rs : List Row) (p : verifyAll lo hi n z k t rs = true)
    (q : exponentCheck rs = true) : WithExponent lo hi n z := by
  simp only [verifyAll,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨r,a,b,c,_,_⟩,u⟩ := p
  refine ⟨a,rs,verify r,b,c,fun x i w => ?_⟩
  unfold exponentCheck at q
  exact ⟨by simpa only [w,Bool.false_or] using List.all_eq_true.mp u x i,
    by simpa only [w,Bool.false_or,decide_eq_true_eq] using List.all_eq_true.mp q x i⟩
end

section
/-! Obtain the exponent on the complete 9736-row roster with no second list of rows. -/
open Lean Meta Elab Tactic

/- Read only the leftmost branch of the original joint proof. All other
subtrees use the strip inequality. The first 72 rows need only one new
integer comparison for each of the two non-skipped rows. -/
private meta def readFirstRows (depth : ℕ) (term : Expr) : MetaM Expr := do
  let depth+1 := depth | throwError "Unexpected height of the first block"
  let term := term.consumeMData
  if term.isAppOfArity ``done 8 then
    let xs := term.getAppArgs
    let cmp ← mkEq (mkApp (mkConst ``exponentCheck) xs[6]!) (mkConst ``Bool.true)
    return mkAppN (mkConst ``checked_exponent) (xs.push (← mkDecideProof cmp))
  if term.isAppOf ``Done.add then
    let xs := term.getAppArgs
    let l ← readFirstRows depth xs[xs.size-2]!
    let r := xs[xs.size-1]!
    let ty ← inferType r
    unless ty.isAppOfArity ``Done 6 do throwError "Expected a Done subtree"
    let y ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 189,ty.getAppArgs[0]!])
    let u ← mkAppM ``Done.withExponent #[r,y]
    return ← mkAppM ``WithExponent.add #[l,u]
  let .const nm _ := term | throwError "Expected a cached lemma"
  let .thmInfo h ← getConstInfo nm | throwError "Missing first block proof"
  readFirstRows depth h.value

set_option maxRecDepth 8192 in
theorem first_with_exponent : WithExponent 1 4443 720 441 := by
  run_tac
    closeMainGoal `first_with_exponent (← readFirstRows 12 (mkConst ``joint1))

theorem all_with_exponent : WithExponent 1 60000 9736 499 :=
  (first_with_exponent.add ((joint4443.withExponent (by decide)).add
    (joint7628.withExponent (by decide)))).add (large_table.withExponent (by decide))
end

section
/-! Preserve the choice of row and the two residual checks on the whole certified set. -/
/-- Preserve the residual tests on the very same row as the two
normalization ranks and the elliptic exponents. -/
def Step (d m : ℕ) : Prop :=
  ∃ r : Row, ∃ L : Fin 3 → ℕ → ℤ, r.d = d ∧ r.m = m ∧ Witness r L ∧
    residualTests r.d r.m r.a r.b ∧ 5 ≤ 19*(r.m:ℤ)-6*r.d

theorem all_steps :
    ∃ U S : Finset (ℕ × ℕ), U.card = 9736 ∧ S.card = 499 ∧ (U \ S).card = 9237 ∧
      ((U \ S).filter (fun p => 8184 ≤ p.2)).card = 8408 ∧ S ⊆ U ∧
      (∀ d m : ℕ, (d,m) ∈ U ↔ 1 ≤ m ∧ m < 60000 ∧ Strip d m) ∧
      (∀ d m, (d,m) ∈ S → m < 8184) ∧ ∀ d m, (d,m) ∈ U \ S → Step d m := by
  obtain ⟨_,rs,r,h,i,f⟩ := all_with_exponent
  let xs := rs.filter Row.skip
  have e : (pairs xs).card = 499 := by
    rw [pairs_card (r.unique.sublist (List.filter_sublist.map Row.m))]
    exact (List.countP_eq_length_filter ..).symm.trans i
  have l : pairs xs ⊆ pairs rs := by
    rintro ⟨d,m⟩ c
    obtain ⟨x,w,g⟩ := in_pairs.mp c
    exact in_pairs.mpr ⟨x,(List.mem_filter.mp w).1,g⟩
  have y := (pairs_card r.unique).trans h
  have skip (d m : ℕ) (j : (d,m) ∈ pairs xs) : m < 8184 := by
    obtain ⟨x,u,rfl,rfl⟩ := in_pairs.mp j
    obtain ⟨a,b⟩ := List.mem_filter.mp u
    exact Row.skipped (r.checked x a).2.2 b
  refine ⟨pairs rs,pairs xs,y,e,?_,?_,l,fun _ _ => r.exact,skip,?_⟩
  · rw [card_sdiff_of_subset l,y,e]
  · obtain ⟨V,_,v,_,_,_,c,_⟩ := middle_partition
    rw [← v]
    apply congrArg Finset.card
    ext ⟨d,m⟩
    simp only [mem_filter,mem_sdiff,r.exact,c]
    by_cases q : (d,m) ∈ pairs xs
    · have := skip _ _ q
      omega
    exact ⟨fun z => ⟨z.2,z.1.1.2⟩,fun z => ⟨⟨⟨by omega,z.2⟩,q⟩,z.1⟩⟩
  intro d m y
  obtain ⟨b,c⟩ := mem_sdiff.mp y
  obtain ⟨x,w,rfl,rfl⟩ := in_pairs.mp b
  have v : x.skip = false := by
    by_contra! b
    exact c (in_pairs.mpr ⟨x,List.mem_filter.mpr ⟨w,by simpa using b⟩,rfl,rfl⟩)
  have k := (r.checked x w).2.2
  obtain ⟨L,p⟩ := witness k v (f x w v).1
  exact ⟨x,L,rfl,rfl,p,of_decide_eq_true (Bool.and_eq_true_iff.mp (Row.base k v)).2,(f x w v).2⟩
end

end
end EPI.Tail.Middle.One
