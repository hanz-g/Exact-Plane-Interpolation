import EPI.CobleFixed
import EPI.LeadingForms

/-! Prime restrictions at infinity, at a marking and in the affine plane. -/

namespace EPI.Mixed.Moving
noncomputable section
set_option autoImplicit false
open Finset Module EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.PolynomialJet EPIOneMarkedRees EPI.Leading BiranII
open EPI.Incidence.Coble renaming norm → sqD
variable {K : Type*} [Field K] {v : Ten → K × K} {D A B C X Y : Div}

section
/-! Restriction to the line at infinity, including arbitrary signed orders. -/
theorem restrict_infinity (v : Ten → K × K) (D : Div) :
    h0 v D ≤ h0 v (D-plane)+(pair D plane+1).toNat := by
  by_cases h : 0 < D.1
  · have x : 0 ≤ (D-plane).1 := by change 0 ≤ D.1-1;omega
    have w : ordersOf (D-plane) = ordersOf D := by funext i; simp [ordersOf,plane]
    have t : (D-plane).1.toNat+1 = D.1.toNat := by change (D.1-1).toNat+1=_;omega
    rw [h0_eq h.le,h0_eq x,sections,sections,system_dimension,system_dimension,w,t,
      commute,plane_pair,← graded]
    let := forms_finite K D.1.toNat
    have u := Submodule.finrank_mono (symbol_le (ordersOf D) v D.1.toNat)
    rw [forms_rank] at u
    omega
  rw [commute,plane_pair]
  rcases (le_of_not_gt h).eq_or_lt with p|p
  · have := degree_zero_bound v p
    omega
  rw [h0_negative p]
  omega
end

section
/-! Restriction to an exceptional component via its first possibly nonzero binary form. -/
open MvPolynomial

theorem restrict_exceptional (v : Ten → K × K) (D : Div) (i : Ten) :
    h0 v D ≤ h0 v (D-exceptional i)+(pair D (exceptional i)+1).toNat := by
  rcases lt_or_ge D.1 0 with m|m
  · rw [h0_negative m]
    omega
  rcases lt_or_ge (pair D (exceptional i)) 0 with h|h
  · rw [fixed_exceptional v i h]
    omega
  rw [exceptional_pair] at h ⊢
  let k := ordersOf D i
  let j : sections v D →ₗ[K] forms K k :=
    (((top k).comp (EPI.PolynomialJet.shift (v i)).toLinearMap).domRestrict
      (sections v D)).codRestrict _ (fun _ => homogeneousComponent_mem ..)
  have g : ∀ f : LinearMap.ker j, f.val.val ∈ sections v (D-exceptional i) := by
    intro f
    obtain ⟨d,w⟩ := mem_sections.mp f.val.property
    refine mem_sections.mpr ⟨by simpa using d,?_⟩
    intro a
    by_cases p : a=i
    · subst a
      rw [show ordersOf (D-exceptional i) i = k+1 by
        simp [ordersOf,k,exceptional];omega]
      by_contra b
      have t : ExactOrder (v i) f.val.val k := ⟨w i,b⟩
      exact t.initial (congrArg Subtype.val (LinearMap.mem_ker.mp f.property))
    rw [show ordersOf (D-exceptional i) a = ordersOf D a by simp [ordersOf,exceptional,p]]
    exact w a
  let H : LinearMap.ker j →ₗ[K] sections v (D-exceptional i) :=
    ((sections v D).subtype.comp (LinearMap.ker j).subtype).codRestrict _ g
  have inj : Function.Injective H := by
    intro x y e
    have k := congrArg (fun z : sections v (D-exceptional i) => z.val) e
    exact Subtype.ext (Subtype.ext k)
  have hl := LinearMap.finrank_le_finrank_of_injective inj
  let := forms_finite K k
  have t := j.finrank_range_add_finrank_ker
  have u := Submodule.finrank_le (LinearMap.range j)
  rw [forms_rank] at u
  rw [h0_eq m,h0_eq (by simpa using m : 0 ≤ (D-exceptional i).1)]
  rw [← t,add_comm]
  apply Nat.add_le_add hl
  exact u.trans (by unfold k ordersOf; omega)

theorem restrict [IsAlgClosed K] (a : Component v A) (i : Function.Injective v) (D : Div) :
    h0 v D ≤ h0 v (D-A)+(pair D A+1).toNat := by
  cases a with
  | atInfinity => exact restrict_infinity v D
  | exceptional j => exact restrict_exceptional v D j
  | curve u p => exact u.restrict_le i p D
end

section
/-! Component selection and a strictly decreasing nonnegative integer measure. -/
/-- A negative total intersection occurs on a component of the given divisor. -/
theorem find_negative (h : Effective v A) (b : pair D A < 0) :
    ∃ R, Component v R ∧ Effective v (A-R) ∧ pair D R < 0 := by
  suffices w : Effective v A ∧ (pair D A < 0 →
      ∃ R, Component v R ∧ Effective v (A-R) ∧ pair D R < 0) from w.2 b
  apply h.induction
  · exact ⟨Effective.zero v,by simp [pair]⟩
  · intro R c
    exact ⟨c.effective,fun p => ⟨R,c,by simpa using Effective.zero v,p⟩⟩
  intro X Y x y
  refine ⟨x.1.add y.1,?_⟩
  rw [add_pair]
  intro t
  rcases lt_or_ge (pair D X) 0 with i|i
  · obtain ⟨R,r,e,f⟩ := x.2 i
    exact ⟨R,r,by rw [add_sub_right_comm];exact e.add y.1,f⟩
  obtain ⟨R,r,e,f⟩ := y.2 (by omega)
  exact ⟨R,r,by rw [add_sub_assoc];exact x.1.add e,f⟩

theorem find_positive (h : Effective v A) (b : 0 < pair D A) :
    ∃ R, Component v R ∧ Effective v (A-R) ∧ 0 < pair D R := by
  obtain ⟨R,r,e,g⟩ := find_negative (D:=-D) h (by rw [pair_neg];omega)
  rw [pair_neg] at g
  exact ⟨R,r,e,by omega⟩

theorem degree_nonneg (s : StrictBound v) (h : Effective v A) :
    0 ≤ (projection A).1 := by
  by_cases z : A = 0
  · simp [z]
  exact (s h z).1.le

theorem shorter (s : StrictBound v) (x : Effective v A) (b : Effective v (D-A))
    (z : D-A ≠ 0) : (projection A).1.toNat < (projection D).1.toNat := by
  have p := (s b z).1
  have u := degree_nonneg s x
  have g := project_add (D-A) A
  rw [sub_add_cancel] at g
  rw [g,Prod.fst_add]
  omega

theorem rest (s : StrictBound v) (b : Component v A) (x : Effective v (D-A)) :
    (projection (D-A)).1.toNat < (projection D).1.toNat :=
  shorter s x (by rw [sub_sub_cancel];exact b.effective)
    (by rw [sub_sub_cancel];exact b.nonzero)

theorem neq_sum (s : StrictBound v) (x : Effective v A) (y : Effective v B)
    (b : B ≠ 0) : A+B ≠ 0 := by
  have u := degree_nonneg s x
  have p := (s y b).1
  intro h
  have g := project_add A B
  rw [h,project_zero] at g
  have e := congrArg Prod.fst g
  rw [Prod.fst_add] at e
  change 0 = _ at e
  omega
end

end
end EPI.Mixed.Moving
