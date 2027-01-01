import EPI.ConicTriangleArc

/-! Verify the two conics against the actual moving fourth point.
Both identities only require nonvanishing denominators. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

namespace Triangle
variable (p x y z t : K)

def M : R K := P p x y z + C (t*unit x y z t)*W p x y z

theorem M_regular : Family (M p x y z) :=
  (Family.fixed _).add ((Family.alg (A:=R K) ((param K).mul (unit_regular x y z))).mul
    (Family.fixed _))

theorem hom_M : IsHomogeneous (M p x y z t) 1 :=
  (hom_P p x y z).add (lin _ (hom_W p x y z))

theorem point_U (ht : t ≠ 0) (hd : den x y t ≠ 0) :
    passes (point p x y z t) (U p) (L p x y z) := by
  rw [passes,point,U_val,L_eval]
  have h := path_identity x y z t hd
  unfold den at h
  apply mul_left_cancel₀ ht
  rw [mul_zero]
  linear_combination h + (pathX x y z t+z) * mul_inv_cancel₀ ht

theorem point_V (ht : t ≠ 0) (hd : denominator x y z t ≠ 0) :
    passes (point p x y z t) (V p (t*unit x y z t)) (M p x y z t) := by
  rw [passes,point,V_val,M,map_add,map_mul,eval_C,P_eval,W_eval]
  have h := unit_identity x y z t hd
  unfold numerator denominator at h
  apply mul_left_cancel₀ ht
  rw [mul_zero]
  linear_combination h + (1+unit x y z t*(t*t⁻¹+1)+
    t*unit x y z t*(z*(x+y)-x*y))*mul_inv_cancel₀ ht

theorem through_V : Through p x y z (V p (t*unit x y z t)) (M p x y z t) := by
  have m (a : K × K) (u : passes a (axis p^2) (P p x y z))
      (v : passes a (X 1^2) (W p x y z)) :
      passes a (V p (t*unit x y z t)) (M p x y z t) := by
    simp only [passes,M,V,map_add,map_mul,eval_C]
    unfold passes at u v
    linear_combination u + (t*unit x y z t)*v
  obtain ⟨a,b,c⟩ := P_through p x y z
  obtain ⟨d,e,f⟩ := W_through p x y z
  exact ⟨m _ a d,m _ b e,m _ c f⟩

theorem first :
    ∀ᶠ t in cofinite, Pencil (origin p) (B p x y z) (D p x y z)
      (point p x y z t) (U p) (L p x y z) := by
  have nt : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  obtain ⟨a,b,c⟩ := L_through p x y z
  filter_upwards [nt,(den_regular x y).nonzero (by simp [den])] with t h hd
  exact pencil (hom_U _) (hom_L _ _ _ _) a b c (point_U _ _ _ _ _ h hd)

theorem second :
    ∀ᶠ t in cofinite, Pencil (origin p) (B p x y z) (D p x y z)
      (point p x y z t) (V p (t*unit x y z t)) (M p x y z t) := by
  have nt : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  filter_upwards [nt,(denominator_regular x y z).nonzero (by simp [denominator])] with t h hd
  obtain ⟨a,b,c⟩ := through_V p x y z t
  exact pencil (hom_V _ _) (hom_M _ _ _ _ _) a b c (point_V _ _ _ _ _ h hd)

end Triangle

end
end EPI.Quartet.Conic
