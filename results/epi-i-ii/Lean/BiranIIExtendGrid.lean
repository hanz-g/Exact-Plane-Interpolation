import BiranIICancelFinite

/-! Two perpendicular systems of denominators cut out a finite grid.
Sections on this pair of distinguished opens therefore extend over
the grid. -/
namespace BiranII
open Polynomial
noncomputable section
variable {K : Type*} [Field K] {f g : K × K → K}

theorem vertical_finite (Q : K[X]) : finitePlane (alongX Q) := by
  have e : alongX Q = ∑ j ∈ Finset.range (Q.natDegree+1), fun p : K × K =>
      Q.coeff j * p.1^j * p.2^0 := by
    funext p
    simp only [alongX,pow_zero,mul_one,Finset.sum_apply]
    exact eval_eq_sum_range' (Nat.lt_succ_self _) _
  rw [e]
  exact finite_plane_sum _ _ (fun _ _ => finite_monomial _ _ _)

def crossDenom (s : List K) := (s.map horizontal).prod

theorem cross_finite (s : List K) : finitePlane (crossDenom s) := by
  induction s with
  | nil => exact finite_const 1
  | cons b s ih => exact finite_plane_mul (horizontal_finite b) ih

theorem extend_grid [Infinite K] (Q : K[X]) (hQ : Q ≠ 0) (s : List K)
    (hf : finitePlane f) (hg : finitePlane g)
    (e : f * alongX Q = g * crossDenom s) :
    ∃ F : K × K → K, finitePlane F ∧ F * crossDenom s = f ∧ F * alongX Q = g := by
  induction s generalizing f with
  | nil =>
    change f * alongX Q = g * 1 at e
    rw [mul_one] at e
    exact ⟨f,hf,mul_one _,e⟩
  | cons b s ih =>
    change f * alongX Q = g * (horizontal b * crossDenom s) at e
    have he : ∀ t, f (t,b) = 0 := by
      apply horizontal_zero hf Q hQ
      intro t
      have h := congrFun e (t,b)
      simpa only [Pi.mul_apply,alongX,horizontal,sub_self,zero_mul,mul_zero] using h
    obtain ⟨u,hu,eu⟩ := horizontal_split b hf
    have eq : f = u * horizontal b := funext fun p => by
      have h := eu p
      rw [he,sub_zero] at h
      exact h
    have ec : u * alongX Q = g * crossDenom s := by
      apply cancel_finite_plane (finite_plane_mul hu (vertical_finite Q))
        (finite_plane_mul hg (cross_finite s)) (horizontal_finite b)
        ⟨(0,b+1),by simp [horizontal]⟩
      rw [eq] at e
      rw [mul_right_comm,e]
      ring
    obtain ⟨F,hF,h₁,h₂⟩ := ih hu ec
    refine ⟨F,hF,?_,h₂⟩
    change F * (horizontal b * crossDenom s) = f
    rw [mul_comm (horizontal b),← mul_assoc,h₁,eq]

end
end BiranII
