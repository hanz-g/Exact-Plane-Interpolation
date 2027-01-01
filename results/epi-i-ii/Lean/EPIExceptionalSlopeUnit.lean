import EPIPaperIMarkedSymbolSpace

/-! When the omitted direction avoids the tangent cone, the
slope coordinate on the other chart becomes a unit on every
finite exceptional neighbourhood of the strict transform. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open MvPolynomial
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam
open EPIPaperI.ActualInitialWeightIdeals
universe u v w
variable {K : Type u} [Field K] {A : Type v} [CommRing A] {B : Type w} [CommRing B]

theorem at_origin (F : Bin A) :
    ∃ g h : Bin A, F = C (constantCoeff F) + X 0 * g + X 1 * h := by
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0,0,by simp⟩
  | add f g hf hg =>
    obtain ⟨a,b,u⟩ := hf
    obtain ⟨c,d,w⟩ := hg
    refine ⟨a+c,b+d,?_⟩
    rw [map_add,map_add]
    linear_combination u + w
  | mul_X f i =>
    fin_cases i
    · exact ⟨f,0,by simp [mul_comm]⟩
    · exact ⟨0,f,by simp [mul_comm]⟩

theorem slope_invertible {F : Bin A} (h : IsUnit (constantCoeff F))
    (π : Bin A →+* B) (z : π F = 0) (nil : IsNilpotent (π (X 0))) : IsUnit (π (X 1)) := by
  obtain ⟨g,r,e⟩ := at_origin F
  have s := congrArg π e
  rw [z,map_add,map_add,map_mul,map_mul] at s
  have w : IsNilpotent (π (X 0) * π g) := by
    obtain ⟨n,hn⟩ := nil
    exact ⟨n,by rw [mul_pow,hn,zero_mul]⟩
  have u := w.isUnit_add_left_of_commute ((h.map (C (σ := Fin 2))).map π) (Commute.all _ _)
  apply isUnit_of_mul_isUnit_left (y := π r)
  rw [eq_neg_of_add_eq_zero_right s.symm]
  exact u.neg

theorem shift_transport {m : ℕ} {u z : A} {v : Fin (m+1) → A}
    (φ : A →+* B) (h : ∀ j, φ (shift u z v j) = 0)
    {c t : B} (b : B) (r : φ u * b = c) (a : φ u ∣ t - φ z) :
    ∀ j, shift c t (φ ∘ v) j = 0 := by
  obtain ⟨d,hd⟩ := a
  have e : shift (φ u) (φ z) (φ ∘ v) = 0 :=
    funext fun j => (map_shift φ _ _ _ j).symm.trans (h j)
  have y := shift_comp b d (φ u) (φ z) (φ ∘ v)
  rw [e,r,← hd,sub_add_cancel] at y
  intro j
  rw [← y]
  simp [shift]

end
end EPI.Incidence.Coble.TwoWeights
