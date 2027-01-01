import EPI.CobleRestrictionBound

/-! Plane polynomials with relaxed bounds as sums of prime plane classes, the line at infinity and exceptional classes. The decomposition is valid for any marking. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

def exceptional (i : Ten) : Div := (0,fun k => if k=i then -1 else 0)

@[simp] theorem exceptional_degree (i : Ten) : (exceptional i).1 = 0 := rfl

@[simp] theorem exceptional_k (i : Ten) : Kdot (exceptional i) = -1 := by
  simp [k_formula,exceptional]

@[simp] theorem exceptional_norm (i : Ten) : norm (exceptional i) = -1 := by
  simp [norm_formula,exceptional,ite_pow]

theorem Effective.zero (v : Ten → K × K) : Effective v 0 :=
  (actual_unit v isUnit_one).effective

theorem Effective.slack (v : Ten → K × K) (h : 0 ≤ a.1) (t : ∀ i, a.2 i ≤ 0) :
    Effective v a := by
  refine ⟨h,1,mem_sections.mpr ⟨by simp,fun i => ?_⟩,one_ne_zero⟩
  simp [ordersOf,Int.toNat_of_nonpos (t i)]

theorem Effective.plane (v : Ten → K × K) : Effective v plane :=
  Effective.slack _ (by decide) (fun _ => le_rfl)

theorem Effective.exceptional (v : Ten → K × K) (i : Ten) : Effective v (exceptional i) :=
  Effective.slack _ le_rfl fun k => by simp [Coble.exceptional];split <;> decide

theorem Effective.add (x : Effective v a) (y : Effective v b) : Effective v (a+b) := by
  obtain ⟨d,f,l,p⟩ := x
  obtain ⟨e,g,t,q⟩ := y
  exact ⟨add_nonneg d e,f*g,sections_mul d e l t,mul_ne_zero p q⟩

theorem Effective.multiple (h : Effective v a) (n : ℕ) : Effective v (n • a) := by
  induction n with
  | zero => rw [zero_smul];exact Effective.zero _
  | succ n ih => rw [succ_nsmul];exact ih.add h

inductive Component (v : Ten → K × K) : Div → Prop
  | atInfinity : Component v plane
  | exceptional (i : Ten) : Component v (Coble.exceptional i)
  | curve {a : Div} {f : R K} (u : Actual v a f) (h : Prime f) : Component v a

theorem Component.effective (u : Component v a) : Effective v a := by
  cases u with
  | atInfinity => exact Effective.plane _
  | exceptional i => exact Effective.exceptional _ i
  | curve g _ => exact g.effective

theorem Component.adjunction [IsAlgClosed K] (u : Component v a)
    (i : Function.Injective v) : -2 ≤ norm a + Kdot a := by
  cases u with
  | atInfinity => simp [norm_formula,k_formula,plane]
  | exceptional j => simp
  | curve g p => exact g.adjunction p i

end
end EPI.Incidence.Coble
