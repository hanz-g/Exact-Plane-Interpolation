import EPI.NormalProduct

/-! Prescribe every quadratic covector on the normalization by an actual twenty-coordinate velocity. The kernel on quartics is exactly the first-order decic lift condition. -/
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

variable [CharZero K] [IsAlgClosed K]

abbrev Quadratics (K : Type*) [Field K] := forms K 2 2

theorem quadratic_duality (e : FieldOfDefinition →+* K) :
    ∃ B : Coker (site (point e)) J ≃ₗ[K] Dual K (Quadratics K),
      ∀ u : LocalData K, ∀ f ∈ sections (site (point e)) Cusp.quartic, ∀ q : Quadratics K,
      residualRelation (point e) 4 2 1 f q.val →
        B (obstruction (site (point e)) J u) q = functional e (scale f u) := by
  obtain ⟨D,t⟩ := full_pairing e
  obtain ⟨A,h⟩ := quartic_equiv e
  refine ⟨D.trans A.symm.dualMap,?_⟩
  intro u f b q r
  have a : A ⟨f,b⟩ = q := Subtype.ext ((h ⟨f,b⟩).unique r)
  rw [LinearEquiv.trans_apply,t,← a]
  change normalForm e u (A.symm (A ⟨f,b⟩)) = _
  rw [A.symm_apply_apply]
  rfl

theorem prescribed (e : FieldOfDefinition →+* K) (z : Equation (point e) F)
    (l : Dual K (Quadratics K)) :
    ∃ w : Motion K, (sexticLift (site (point e)) (affine F) w ↔ l = 0) ∧
      ∀ f ∈ sections (site (point e)) Cusp.quartic, ∀ q : Quadratics K,
        residualRelation (point e) 4 2 1 f q.val →
        (Lift (site (point e)) decic (affine F * f) w ↔ l q = 0) := by
  obtain ⟨B,h⟩ := quadratic_duality e
  obtain ⟨w,m⟩ := normal_surjective e z (B.symm l)
  have r : B (normal (site (point e)) (affine F) w) = l := by rw [m,B.apply_symm_apply]
  refine ⟨w,?_,?_⟩
  · rw [sextic_iff,← r,map_eq_zero_iff _ B.injective]
  intro f b q a
  rw [← r,normal,LinearMap.comp_apply,h _ f b q a]
  exact decic_iff e (affine_sextic e z).1.mem (g:=⟨f,b⟩)

theorem choose_pencil (e : FieldOfDefinition →+* K) (z : Equation (point e) F) :
    ∃ w : Motion K, ¬sexticLift (site (point e)) (affine F) w ∧
      ∀ f ∈ sections (site (point e)) Cusp.quartic, ∀ q : Quadratics K,
        residualRelation (point e) 4 2 1 f q.val →
        (Lift (site (point e)) decic (affine F * f) w ↔ ∃ a b, q.val = quadratic a b) := by
  let l : Dual K (Quadratics K) := {
    toFun q := eval ![0,1] q.val - 2 * eval ![1,0] q.val
    map_add' q r := by simp only [Submodule.coe_add,map_add];ring
    map_smul' c q := by simp [smul_eq_C_mul];ring
  }
  obtain ⟨w,a,b⟩ := prescribed e z l
  refine ⟨w,fun v => ?_,fun f t q r => (b f t q r).trans (sub_eq_zero.trans (pencil_iff q.property))⟩
  have d := DFunLike.congr_fun (a.mp v) ⟨MvPolynomial.X 1^2,isHomogeneous_X_pow _ _⟩
  simp [l] at d

end
end EPI.Incidence.Coble.Normal
