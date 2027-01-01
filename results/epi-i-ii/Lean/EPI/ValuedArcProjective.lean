import EPI.ValuedArcForms

/-! A singular point specializing to an old node is in the affine chart. Read its affine coordinates in the valuation ring without postulating a lift of the point. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}

theorem Singular.scale (h : Singular P F) (m : F.IsHomogeneous d) (c : K) :
    Singular (c • P) F :=
  ⟨by rw [m.eval_smul,h.1,mul_zero],fun i => by rw [m.pderiv.eval_smul,h.2 i,mul_zero]⟩

theorem Singular.affine_at (h : Singular (planePoint p) F) :
    Singular (markCoordinate p) (affine F) :=
  ⟨by rw [affine_value,h.1],fun i => by rw [affine_partial,h.2]⟩

theorem affine_chart (r : At π P P') (m : P ≠ 0) (t : K) (k : P = t • planePoint p) :
    ∃ b : L × L, At π (markCoordinate p) (markCoordinate b) ∧
      P' 0 ≠ 0 ∧ P' = P' 0 • planePoint b := by
  have h : t ≠ 0 := fun a => m (by rw [k,a,zero_smul])
  have q : P 0 = t := by rw [k];simp [planePoint]
  have n : P 0 ≠ 0 := q ▸ h
  have g := (r 0).ne n
  refine ⟨(P' 1/P' 0,P' 2/P' 0),?_,g,?_⟩
  · have a (i : Fin 3) : Related π (planePoint p i) (P' i/P' 0) := by
      have z := (r i).mul ((r 0).inv n)
      rw [q,k,Pi.smul_apply,smul_eq_mul,mul_comm t,mul_assoc,mul_inv_cancel₀ h,mul_one,
        ← div_eq_mul_inv] at z
      exact z
    intro i
    fin_cases i
    · exact a 1
    exact a 2
  funext i
  fin_cases i <;>simp [planePoint,mul_div_cancel₀ _ g]

theorem specialize_mark [CharZero K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (t : Linked π F G) (d : G.IsHomogeneous 6)
    (m : Normalizes π) (n : P' ≠ 0) (h : Singular P' G) :
    ∃ (i : Ten) (z : L × L), At π (markCoordinate (site (point e) i)) (markCoordinate z) ∧
      Singular (markCoordinate z) (affine G) ∧ P' 0 ≠ 0 ∧ P' = P' 0 • planePoint z := by
  obtain ⟨c,v,b,w,a⟩ := m _ n
  have s := (h.scale d c).specialize t a
  obtain ⟨u,r⟩ := (l.singular_iff (opens e) (point_solves e)).mp s
  obtain ⟨i,rfl⟩ := reordered.2 u
  obtain ⟨x,k⟩ := r.scale (mark_ne (opens e) (point_solves e) _)
  change v = x • Image.mark (point e) (ordered i) at k
  rw [homogeneous e i,smul_smul] at k
  obtain ⟨z,j,u,y⟩ := affine_chart (P':=c • P') a w _ k
  have g : P' 0 ≠ 0 := right_ne_zero_of_mul u
  have p : P' = P' 0 • planePoint z := by
    have u := congrArg (fun x : Fin 3 → L => c⁻¹ • x) y
    change c⁻¹ • (c • P') = c⁻¹ • ((c * P' 0) • planePoint z) at u
    rwa [smul_smul,smul_smul,← mul_assoc,inv_mul_cancel₀ b,one_mul,one_smul] at u
  have v := h.scale d (P' 0)⁻¹
  have u' : (P' 0)⁻¹ • P' = planePoint z := by
    conv_lhs => rhs;rw [p]
    rw [smul_smul,inv_mul_cancel₀ g,one_smul]
  rw [u'] at v
  exact ⟨i,z,j,v.affine_at,g,p⟩

end
end EPI.Incidence.Coble.ValuedArc
