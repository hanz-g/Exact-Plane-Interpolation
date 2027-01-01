import EPI.UpperRecursion
import EPI.EdgeVanishing

/-! Recover the quotient trace on the graph as a single polynomial of
degree H+2P−20U with ten twisted value comparisons. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

variable {K : Type*} [Field K] {H P U L N : ℕ}
variable {A B D : Contact → K}

def values (A B : Contact → K) (f : K[X]) :=
  ∀ g i, f.eval (A (g,i,false)) * B (g,i,false) =
    f.eval (A (g,i,true)) * B (g,i,true)

def weights (A B : Contact → K) (U : ℕ) (e : Contact) := den A e ^ U * B e

theorem j_zero (A B D : Contact → K) (v : Col H P → K) (e : Contact) :
    (J A B D v e).coeff 0 = (Rect.graph v 0).eval (A e) * B e := by
  have z (b : Col H P) : (binary K H b.1.val).coeff 0 = 1 := by
    simp [binary,coeff_zero_eq_eval_zero]
  rw [J_coeff,← branch_sum A B D]
  simp only [z,one_mul]

theorem const_iff (v : Col H P → K) :
    Matched A B D v 0 ↔ values A B (Rect.graph v 0) := by
  constructor
  · intro h g i
    have e := h g i 0 le_rfl
    rwa [j_zero,j_zero] at e
  intro h g i k hk
  rw [show k = 0 by omega,j_zero,j_zero]
  exact h g i

theorem quotient (reg : Regular A) (v : Space A B D H P U L)
    (size : H+2*P = 20*U+N) :
    ∃ f : K[X], Rect.graph v.val 0 = reflected A ^ U * f ∧ f.natDegree ≤ N ∧
      values A (weights A B U) f := by
  have b := (member reg _).mp v.property
  have a := b.1 0
  rw [Nat.mul_zero,Nat.sub_zero] at a
  obtain ⟨f,hf⟩ := a
  refine ⟨f,hf,?_,?_⟩
  · by_cases z : f = 0
    · simp [z]
    have t := graph_bound v.val 0
    rw [hf,natDegree_mul (reflected_ne _ _) z,reflected_degree] at t
    omega
  intro g i
  have e := b.2 g i 0 (Nat.zero_le _)
  rw [j_zero,j_zero,hf,eval_mul,eval_mul,eval_pow,eval_pow,
    reflected_eval,reflected_eval] at e
  unfold weights
  linear_combination e

theorem trace_bound (reg : Regular A) (B D : Contact → K)
    (size : H+2*P = 20*U+N) (L : ℕ) :
    finrank K (LinearMap.range (restriction A B D H P U L)) ≤
      finrank K (Space A (weights A B U) D N 0 0 0) := by
  let s := Space A (weights A B U) D N 0 0 0
  let r := LinearMap.range (restriction A B D H P U L)
  refine via_image (K:=K) (V:=↥r) (W:=↥s) (Z:=K[X]) r.subtype
    ((LinearMap.mulLeft K (reflected A ^ U)).comp
      (restriction A (weights A B U) D N 0 0 0)) r.subtype_injective ?_
  rintro ⟨_,v,rfl⟩
  obtain ⟨f,hf,b,h⟩ := quotient reg v size
  let w := read N 0 (C f)
  have e : Rect.graph w 0 = f := by
    have z : Bidegree N 0 (C f) := by
      rw [bidegree_iff,Bivariate.swap_C,natDegree_map,natDegree_C]
      exact ⟨le_rfl,b⟩
    rw [graph_zero,show encode w = C f from encode_read z,eval_C]
  have m : w ∈ s := by
    apply (member reg w).mpr
    refine ⟨fun j => by simp,(const_iff w).mpr ?_⟩
    rwa [e]
  refine ⟨⟨w,m⟩,?_⟩
  change Rect.graph v.val 0 = reflected A ^ U * Rect.graph w 0
  rwa [e]

end
end EPI.Roster.Upper
