import EPI.ImplicitSeries

/-! Applying the implicit theorem to the actual thirty-three incidence polynomials. The output values may now be arbitrary series with zero constant coefficient. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {n : ℕ} {u v : ι → K}

variable {F : κ → Expression ι}

open PowerSeries
variable {x y : ι → PowerSeries K} {w : κ → PowerSeries K}

variable {r : ℕ}

def universal (ι : Type*) (i : ι) : Expression ι := MvPolynomial.X (some i)

def present (F : Equations ι) : ι → Expression ι := value F (universal ι)

theorem present_eval (F : Equations ι) (h : A) (x : ι → A) :
    run (present F) h x = value F x := by
  have t : (atValue h x) ∘ (universal ι) = x := funext fun i => input _ _ _
  exact (value_map (atValue h x) F (universal ι)).trans (by rw [t])

variable [Fintype ι] [DecidableEq ι]

theorem incidence_smooth {F : Equations ι} (b : value F u = 0)
    (t : IsUnit (slope F u u).det) : SmoothAt (present F) u := by
  have a := (present_eval F 0 u).trans b
  refine ⟨a,(onto_iff a).mpr fun y => ?_⟩
  obtain ⟨v,h,_⟩ := Incidence.prescribe b t y
  exact ⟨v,(present_eval _ _ _).trans h⟩

theorem prescribed_values {F : Equations ι} (b : value F u = 0)
    (t : IsUnit (slope F u u).det) {w : ι → PowerSeries K} (h : constantCoeff ∘ w = 0) :
    ∃ y : ι → PowerSeries K, value F y = w ∧ constantCoeff ∘ y = u := by
  have z := incidence_smooth b t
  obtain ⟨y,l,q⟩ := prescribe _ _ z.2 (h.trans z.1.symm)
  rw [present_eval] at l
  exact ⟨y,l,q⟩

end
end EPI.Incidence.Implicit
