import EPI.NormalJet

/-! The chosen transverse velocity forces the first-order slow tangent to be balanced. It suffices that the decic for the second generator lifts to first order. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

variable {i : Fin 9} {j : Ten} {b : Branch} {Q U : H 2 K}

variable {P : K × K} {U W : Fin 2 → K}

variable {u : LocalData K}

open EPI.Leading
variable {w : Motion K} {j₀ g r : R K}

structure Test (x : Point K) (j₀ : R K) (w : Motion K) : Prop where
  transverse : ¬sexticLift (site x) j₀ w
  matched : ∃ f, Probe x f ∧ Lift (site x) decic (j₀*f) w

theorem nonvanishing (e : FieldOfDefinition →+* K) (h : f.IsHomogeneous 1) (r : f ≠ 0)
    (a : 2 * point e 0 ^ 5 * atStart f = pairs (point e) ^ 2 * atEnd (point e) f) :
    Balanced (point e) f := by
  refine ⟨fun b => ?_,a⟩
  rw [b,mul_zero,eq_comm] at a
  have l := (mul_eq_zero.mp a).resolve_left (pow_ne_zero 2 (pairs_ne e))
  have n : point e 4 ≠ 0 := (opens e).top
  obtain ⟨u,v,rfl⟩ := linear_split h
  simp [atEnd,coord,smul_eq_C_mul,n] at l
  subst u
  simp [atStart,coord,smul_eq_C_mul] at b
  subst v
  simp at r

theorem corrected_fill [CharZero K] (e : FieldOfDefinition →+* K)
    (b : f ∈ sections (site (point e)) Cusp.quartic)
    (h : j₀ ∈ sections (site (point e)) J) (t : Lift (site (point e)) decic (j₀*f) w)
    (m : g ∈ ambient K 6) :
    Fill (site (point e)) decic (scale f (derivative j₀ g w)) := by
  rw [lift_iff,product_formula h (quartic_full e),obstruct_iff] at t
  obtain ⟨P,d,y⟩ := t
  have a : f*g ∈ ambient K decic.1.toNat := by
    rw [mem_restrictTotalDegree] at m ⊢
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (mem_sections.mp b).1 m)
  refine ⟨f*g+P,(ambient _ _).add_mem a d,fun i => ?_⟩
  rw [scale,derivative,mul_add,add_sub_add_left_eq_sub]
  exact y i

variable [CharZero K] [IsAlgClosed K]

theorem test_exists (e : FieldOfDefinition →+* K) (z : Equation (point e) F) :
    ∃ w, Test (point e) (affine F) w := by
  obtain ⟨w,h,m⟩ := choose_pencil e z
  obtain ⟨f,b⟩ := probe_exists e
  exact ⟨w,h,f,b,(m _ b.1 ⟨_,quadratic_hom 0 1⟩ b.2).mpr ⟨0,1,rfl⟩⟩

omit [IsAlgClosed K] in
theorem Test.balance (a : Test (point e) j₀ w) (h : j₀ ∈ sections (site (point e)) J)
    (c : slowCorrection (site (point e)) j₀ g w) :
    Balanced (point e) (gradient (site (point e)) (derivative j₀ g w)) := by
  obtain ⟨f,b,l⟩ := a.matched
  obtain ⟨P,t,q⟩ := product_tip b.1 c.2 (corrected_fill e b.1 h l c.1)
  rw [first_site,unshift,unshift] at q
  exact nonvanishing e (homogeneousComponent_isHomogeneous 1 _) (derivative_ne a.transverse c)
    (b.normal t q)

end
end EPI.Incidence.Coble.Normal
