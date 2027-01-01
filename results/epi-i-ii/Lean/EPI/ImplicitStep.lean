import EPI.ImplicitDifferential

/-! Prescribe an arbitrary right hand side to one higher precision. The parameter is fixed to X and never corrected. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {n : ℕ} {u v : ι → K}

variable {F : κ → Expression ι}

open PowerSeries
variable {x y : ι → PowerSeries K} {w : κ → PowerSeries K}

theorem run_map (φ : A →+* B) (F : κ → Expression ι) (h : A) (x : ι → A) :
    φ ∘ run F h x = run F (φ h) (φ ∘ x) :=
  funext fun i => evaluate_map _ _ _ (F i)

theorem continuous (l : 0 < n) (t : Van (X^n) (y-x)) (F : κ → Expression ι) :
    Van (X^n) (run F X y - run F X x) := by
  have a (i) : ∃ c, Change n (x i) (y i) (jet (constantCoeff (x i)) c) := by
    obtain ⟨p,z⟩ := t i
    exact ⟨constantCoeff p,rfl,p,by rw [← z,Pi.sub_apply];abel,rfl⟩
  choose c h using a
  exact fun i => (change_eval (w:=vary (constantCoeff ∘ x) c) l h (F i)).diff

def Correction (n : ℕ) (x y : ι → PowerSeries K) :=
  constantCoeff ∘ y = constantCoeff ∘ x ∧ Van (X^n) (y-x)

def Approx (F : κ → Expression ι) (u : ι → K) (w : κ → PowerSeries K)
    (n : ℕ) (x : ι → PowerSeries K) :=
  constantCoeff ∘ x = u ∧ Van (X^n) (run F X x - w)

theorem improve (r : Function.Surjective (differential F u))
    (l : 0 < n) (t : Approx F u w n x) :
    ∃ y, Approx F u w (n+1) y ∧ Correction n x y := by
  obtain ⟨hu,hx⟩ := t
  obtain ⟨v,s⟩ := r (fun i => coeff n (w i) - coeff n (run F X x i))
  let y := fun i => x i + X^n*C (v i)
  have a (i) : Change n (x i) (y i) (vary u v i) := by
    rw [← hu];exact Change.bump _ _ _
  have b := funext fun i => (a i).keep l
  refine ⟨y,⟨b.trans hu,fun i => vanish_next ?_ ?_⟩,
    b,fun i => (a i).diff⟩
  · have d := (change_eval l a (F i)).diff
    change X^n ∣ run F X y i - run F X x i at d
    rw [Pi.sub_apply,← sub_add_sub_cancel (run F X y i) (run F X x i) (w i)]
    exact dvd_add d (hx i)
  rw [Pi.sub_apply,map_sub,sub_eq_zero]
  have q := (change_eval l a (F i)).coeff_eq
  change coeff n (run F X y i) = coeff n (run F X x i) + differential F u v i at q
  rw [q,s,add_comm,sub_add_cancel]

end
end EPI.Incidence.Implicit
