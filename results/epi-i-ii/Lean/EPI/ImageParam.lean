import EPI.ImageAxes

/-! Pullback along the homogeneous sextic. The second and third coordinates have the two distinguished preimages as common factors. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {d : ℕ} {p : H 3 K}

def V (x : Point K) := Marked.triple (fun j => C (x j) : Point (H 2 K)) (X 0) (X 1)
def pull (x : Point K) : H 3 K →ₐ[K] H 2 K := aeval (V x)

theorem V_eval (x : Point K) (a b : K) :
    (fun i => eval ![a,b] (V x i)) = Marked.triple x a b := by
  funext i
  fin_cases i <;> simp [V,Marked.triple,Marked.binaryX,Marked.binaryY,Marked.binaryZ,map_ofNat]

theorem pull_eval (x : Point K) (p : H 3 K) (a b : K) :
    eval ![a,b] (pull x p) = eval (Marked.triple x a b) p := by
  rw [pull,subst_eval,V_eval]

theorem pull_X (x : Point K) (i : Fin 3) : pull x (X i) = V x i := aeval_X _ _

theorem V_degree (x : Point K) (i : Fin 3) : (V x i).IsHomogeneous 6 := by
  have t (k : ℕ) (h : k ≤ 6) (r : K) :
      (C r * (X 0 : H 2 K)^k * X 1^(6-k)).IsHomogeneous 6 := by
    have a := (isHomogeneous_C_mul_X_pow r (0:Fin 2) k).mul
      (isHomogeneous_X_pow 1 (6-k))
    rwa [Nat.add_sub_of_le h] at a
  have z (r : K) : (C r * (X 0 : H 2 K) * X 1^5).IsHomogeneous 6 := by
    simpa only [pow_one] using t 1 (by decide) r
  fin_cases i
  · exact ((((isHomogeneous_C_mul_X_pow (x 0) 1 6).add (z (x 1))).add
      (t 2 (by decide) (x 2))).add (t 3 (by decide) (x 3))).add (isHomogeneous_X_pow 0 6)
  · have u := ((((z 16).add (t 2 (by decide) (8*x 7))).add
      (t 3 (by decide) (4*x 6))).add (t 4 (by decide) (2*x 5))).add (t 5 (by decide) (x 4))
    simpa [V,Marked.triple,Marked.binaryY,map_ofNat] using u
  have u := (((z 1).add (t 2 (by decide) (x 8))).add
      (t 3 (by decide) (x 9))).add (t 4 (by decide) (x 10))
  simpa [V,Marked.triple,Marked.binaryZ] using u

theorem pull_hom (x : Point K) (h : p.IsHomogeneous d) :
    (pull x p).IsHomogeneous (6*d) :=
  h.aeval _ (V_degree x)

def U (x : Point K) : H 2 K :=
  16*X 1^4+8*C (x 7)*X 0*X 1^3+4*C (x 6)*X 0^2*X 1^2+
    2*C (x 5)*X 0^3*X 1+C (x 4)*X 0^4
def W (x : Point K) : H 2 K :=
  X 1^4+C (x 8)*X 0*X 1^3+C (x 9)*X 0^2*X 1^2+C (x 10)*X 0^3*X 1

theorem factor_y (x : Point K) : V x 1 = (X 0*X 1)*U x := by
  simp [V,Marked.triple,Marked.binaryY,U]
  ring

theorem factor_z (x : Point K) : V x 2 = (X 0*X 1)*W x := by
  simp [V,Marked.triple,Marked.binaryZ,W]
  ring

theorem pull_y_ne [CharZero K] (x : Point K) : pull x (X 1) ≠ 0 := by
  rw [pull_X,factor_y]
  refine mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) ?_
  intro e
  have h := congrArg (eval ![(0:K),1]) e
  norm_num [U] at h

end
end EPI.Incidence.Image
