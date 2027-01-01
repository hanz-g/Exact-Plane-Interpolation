import BiranIITwoCoordinates
import BiranIIGridExtension

/-! Two denominators vanishing on all marked points, including
arbitrarily high powers of them. -/
namespace BiranII
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def xBands (s : List K) : planeRing K := (s.map xMinus).prod
def yBands (s : List K) : planeRing K := (s.map yMinus).prod

theorem x_bands (s : List K) :
    ∃ Q : K[X], Q ≠ 0 ∧ (xBands s).val = alongX Q := by
  induction s with
  | nil =>
    refine ⟨1,one_ne_zero,?_⟩
    funext p
    rw [alongX,eval_one]
    rfl
  | cons b s ih =>
    obtain ⟨P,hp,h⟩ := ih
    refine ⟨(X-C b)*P,mul_ne_zero (X_sub_C_ne_zero _) hp,?_⟩
    funext p
    change (p.1-b)*(xBands s).val p = _
    rw [h,alongX,alongX,eval_mul,eval_sub,eval_X,eval_C]

theorem y_bands (s : List K) : (yBands s).val = crossDenom s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change horizontal b * (yBands s).val = horizontal b * crossDenom s
    rw [ih]

theorem band_powers (f : K → planeRing K) (s : List K) (r : ℕ) :
    ∃ t : List K, (s.map f).prod^r = (t.map f).prod := by
  induction r with
  | zero => exact ⟨[],pow_zero _⟩
  | succ r ih =>
    obtain ⟨t,h⟩ := ih
    exact ⟨t++s,by rw [pow_succ,h,List.map_append,List.prod_append]⟩

theorem band_zero (f : K → planeRing K) (p : K × K) (s : List K)
    {x : K} (h : x ∈ s) (e : affineEvaluation p (f x) = 0) :
    affineEvaluation p (s.map f).prod = 0 := by
  induction s with
  | nil => contradiction
  | cons b s ih =>
    rw [List.map_cons,List.prod_cons,map_mul]
    rcases List.mem_cons.mp h with rfl|h'
    · rw [e,zero_mul]
    rw [ih h',mul_zero]

end
end BiranII
