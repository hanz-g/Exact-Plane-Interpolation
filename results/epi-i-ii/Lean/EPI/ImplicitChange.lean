import EPI.ImplicitComplete

/-! Two series congruent through order n-1 give a tangent vector at their common residue. Multiplication agrees exactly with the dual-number product. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
open PowerSeries
variable {n m : ℕ} {x y x' y' : PowerSeries K}

variable {u v : D K}

structure Change (n : ℕ) (x x' : PowerSeries K) (u : D K) : Prop where
  start : constantCoeff x = u.fst
  factor : ∃ c, x' = x + X^n*c ∧ constantCoeff c = u.snd

theorem Change.fixed (n : ℕ) (x : PowerSeries K) :
    Change n x x (jet (constantCoeff x) 0) := ⟨rfl,0,by simp,by simp⟩

theorem Change.bump (n : ℕ) (x : PowerSeries K) (a : K) :
    Change n x (x+X^n*C a) (jet (constantCoeff x) a) := ⟨rfl,C a,rfl,constantCoeff_C a⟩

theorem Change.add (h : Change n x x' u) (k : Change n y y' v) :
    Change n (x+y) (x'+y') (u+v) := by
  obtain ⟨c,rfl,r⟩ := h.factor
  obtain ⟨d,rfl,t⟩ := k.factor
  exact ⟨by rw [map_add,h.start,k.start];rfl,c+d,by ring,by rw [map_add,r,t];rfl⟩

theorem Change.mul (l : 0 < n) (h : Change n x x' u) (k : Change n y y' v) :
    Change n (x*y) (x'*y') (u*v) := by
  obtain ⟨c,rfl,r⟩ := h.factor
  obtain ⟨d,rfl,t⟩ := k.factor
  refine ⟨by rw [map_mul,h.start,k.start];rfl,x*d+y*c+X^n*c*d,by ring,?_⟩
  simp only [map_add,map_mul,map_pow,constantCoeff_X,zero_pow l.ne',zero_mul,add_zero,
    h.start,k.start,r,t]
  exact (congrArg TrivSqZeroExt.snd (jet_mul u.fst u.snd v.fst v.snd)).symm

theorem Change.diff (h : Change n x x' u) : X^n ∣ x' - x := by
  obtain ⟨c,rfl,_⟩ := h.factor
  exact ⟨c,by ring⟩

theorem Change.coeff_eq (h : Change n x x' u) : coeff n x' = coeff n x + u.snd := by
  obtain ⟨c,rfl,t⟩ := h.factor
  rw [map_add,first_coeff,t]

theorem Change.keep (h : Change n x x' u) (a : 0 < n) :
    constantCoeff x' = constantCoeff x :=
  sub_eq_zero.mp ((map_sub constantCoeff _ _).symm.trans
    (X_dvd_iff.mp (dvd_trans (dvd_pow_self _ a.ne') h.diff)))

end
end EPI.Incidence.Implicit
