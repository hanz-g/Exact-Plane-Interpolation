import EPIPaperICommonLowerTestGraphJets093

/-! I, §7.2. Full lower slope box and the assertion for any phase under the original margins. -/

namespace EPI.Moment.Rotation.LowerTest
noncomputable section
set_option autoImplicit false
open Finset EPI.Moment.Line

section
/-! Direct numerical margins from the four bounds in the slope box. -/
variable {F t s τ σ H n : ℝ}

/-- Nominal estimates at the corner (2.37,1/15). H is S₀ + 1/2. -/
theorem corner (t0 : 2.37 ≤ t) (s0 : 0 < s) (su : s ≤ 1/15)
    (g : (t-s)*F=t^2) (v : t*H=(0.84+s)*F) :
    H < 0.933 ∧ H < t+s-1.5 := by
  have h : (t-s)*H = t*(0.84+s) := by
    apply (mul_left_cancel₀ (show t ≠ 0 by linarith only [t0]))
    linarith only [congrArg (fun x => x*(t-s)) v, congrArg (fun x => (0.84+s)*x) g]
  have p : 0 < t-s := by linarith only [t0,su]
  constructor
  · apply lt_of_mul_lt_mul_left _ p.le
    have m := mul_nonneg (sub_nonneg.mpr t0) (show 0 ≤ 0.093-s by linarith only [su])
    linarith only [h,m,su]
  · apply lt_of_mul_lt_mul_left _ p.le
    have m := mul_nonneg (sub_nonneg.mpr t0) (show 0 ≤ t+0.03-s by linarith only [t0,su])
    have k := mul_nonneg (sub_nonneg.mpr su) (show 0 ≤ 0.87+1/15+s by linarith only [s0])
    linarith only [h,m,k]

/-- Supplied with n(σ₀−σ) ≤ 1, the graph itself controls the perturbation.
In particular there is no derivative or small-perturbation hypothesis. -/
theorem movement (t0 : 2.37 ≤ t) (p : t ≤ τ) (b : τ ≤ F) (fc : F ≤ 2.5)
    (g : (t-s)*F=t^2) (f : (τ-σ)*F=τ^2)
    (m : 0 ≤ n) (step : n*(s-σ) ≤ 1) :
    σ ≤ s ∧ t+s ≤ τ+σ ∧ τ+σ ≤ F ∧ n*(τ-t) ≤ 1.2 := by
  have fp : 0 < F := by linarith only [t0,p,b]
  have e : (s-σ)*F = (τ-t)*(τ+t-F) := by linarith only [g,f]
  have l : 2.24 ≤ τ+t-F := by linarith only [p,fc,t0]
  refine ⟨?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ fp
    linarith only [e,mul_nonneg (sub_nonneg.mpr p) (show 0 ≤ τ+t-F by linarith only [l])]
  · apply le_of_mul_le_mul_right _ fp
    linarith only [e,mul_nonneg (sub_nonneg.mpr p) (show 0 ≤ 2*F-τ-t by linarith only [p,b])]
  · apply le_of_mul_le_mul_right _ fp
    linarith only [f,sq_nonneg (F-τ)]
  · linarith only [mul_le_mul_of_nonneg_left l (mul_nonneg m (sub_nonneg.mpr p)),
      mul_le_mul_of_nonneg_right step fp.le,congrArg (fun x => n*x) e,fc]
end

section
/-! Sharp box, with a single upper bound at the nominal point. -/
variable {F t s τ σ H n b e : ℝ}

theorem estimate (t0 : 2.37 ≤ t) (p : t ≤ τ) (b' : τ ≤ F)
    (g : (t-s)*F=t^2) (f : (τ-σ)*F=τ^2)
    (d : e+(9-(t-s))*n/2 ≤ 0.84) (k : b=t*(n+1))
    (step : n*(τ-t) ≤ 1.2) (v : t*H=(0.84+s)*F) :
    τ*n-b+F+(F/τ)*(e+(9-(τ-σ))*n/2) ≤ H := by
  have tp : 0 < t := by linarith only [t0]
  have eq : t*(H-F+t)=0.84*F := by linarith only [g,v]
  have low : 0.84 ≤ H-F+t := by
    apply le_of_mul_le_mul_left _ tp
    linarith only [eq,p,b']
  have q := mul_le_mul_of_nonneg_right (show n*(τ-t)/2 ≤ H-F+t by linarith only [low,step])
    (sub_nonneg.mpr p)
  have u := tp.trans_le p
  apply le_of_mul_le_mul_left _ u
  rw [mul_add,← mul_assoc τ (F/τ),mul_div_cancel₀ _ u.ne']
  linarith only [congrArg (fun x => τ*x) k,congrArg (fun x => n*x) g,
    congrArg (fun x => n*x) f, mul_le_mul_of_nonneg_left d (u.le.trans b'),q,eq]

/-- The comparison only needs S below the long step B. -/
theorem margins (t0 : 2.37 ≤ t) (s0 : 0 < s) (su : s ≤ 1/15)
    (p : t ≤ τ) (b' : τ ≤ F) (fc : F ≤ 2.5)
    (g : (t-s)*F=t^2) (f : (τ-σ)*F=τ^2)
    (d : e+(9-(t-s))*n/2 ≤ 0.84) (k : b=t*(n+1))
    (m : 0 ≤ n) (step : n*(s-σ) ≤ 1) :
    σ ≤ 1/15 ∧ τ+σ-2 ≤ 1/2 ∧
    let S := τ*n-b+F+(F/τ)*(e+(9-(τ-σ))*n/2)-1/2
    S < 0.434 ∧ S+σ < 1/2 ∧ S < τ+σ-2 := by
  have tp : 0 < t := by linarith only [t0]
  let H := (0.84+s)*F/t
  have v : t*H=(0.84+s)*F := mul_div_cancel₀ _ tp.ne'
  obtain ⟨h,i⟩ := corner t0 s0 su g v
  obtain ⟨j,l,z,w⟩ := movement t0 p b' fc g f m step
  have a := estimate t0 p b' g f d k w v
  exact ⟨j.trans su,by linarith only [z,fc],by linarith only [a,h],
    by linarith only [j,su,a,h],by linarith only [a,i,l]⟩
end

section
/-! Paper I, Lemma 7.2, including high levels for any phase under the original margins. -/
namespace Data

/-- The four numerical bounds of (slopebox) at t=τ₀ and s=σ₀. -/
structure Box (r : Data) (t s : ℝ) : Prop where
  odd : Odd r.n
  nominal : (r.b:ℝ)=t*((r.n:ℝ)+1)
  graph : (t-s)*r.F=t^2
  lower : 2.37 ≤ t
  cap : r.F ≤ 2.5
  pos : 0 < s
  upper : s ≤ 1/15
  delta : (r.e:ℝ)+(9-(t-s))*r.n/2 ≤ 0.84

variable {r : Data} {t s : ℝ} {K : Type*} [Field K] [CharZero K] {v : Fin 3 → K}

theorem Box.valid (h : r.Box t s) (p : t ≤ r.τ) (b : r.τ ≤ r.F) (u : 0 < r.σ)
    (f : (r.τ-r.σ)*r.F=r.τ^2) (step : (r.n:ℝ)*(s-r.σ) ≤ 1) :
    r.Valid ∧ r.S < 0.434 := by
  obtain ⟨j,k,l,m,z⟩ := margins h.lower h.pos h.upper p b h.cap h.graph f h.delta
    h.nominal (Nat.cast_nonneg _) step
  exact ⟨⟨h.odd,by linarith only [p,h.lower],u,by linarith only [j],
    by linarith only [p,h.lower,j],f,m,z,k⟩,l⟩

theorem high_of_margin (h : r.Box t s) (p : t ≤ r.τ) (b : r.τ ≤ r.F) (u : 0 < r.σ)
    (f : (r.τ-r.σ)*r.F=r.τ^2)
    (m : r.S+r.σ < 1/2) (z : r.S+2*(r.F-r.τ-r.σ) < r.F-2)
    (a : ℤ) (y : 1/2 ≤ r.y a) :
    above r.R 0 r.a a ≤ above r.T 0 r.a a := by
  have c : r.τ+r.σ ≤ r.F := by
    apply le_of_mul_le_mul_right _ (show 0 < r.F by linarith only [h.lower,p,b])
    linarith only [f,sq_nonneg (r.F-r.τ)]
  have q : r.Valid := ⟨h.odd,by linarith only [p,h.lower],u,
    by linarith only [c,p,h.lower,h.cap],by linarith only [c,p,h.lower,h.cap],f,m,
    by unfold B; linarith only [z,c],by unfold B;linarith only [h.cap,c]⟩
  exact q.high y

theorem lemma_7_2 (h : r.Box t s) (p : t ≤ r.τ) (b : r.τ ≤ r.F) (u : 0 < r.σ)
    (f : (r.τ-r.σ)*r.F=r.τ^2) (step : (r.n:ℝ)*(s-r.σ) ≤ 1)
    (bl : 0.49 < r.β) (bu : r.β < 1/2) (w : ∀ i, v i ≠ 0) :
    Function.Injective (r.jets v) ∧ ∀ a : ℤ, 1/2 ≤ r.y a →
      above r.R 0 r.a a ≤ above r.T 0 r.a a := by
  obtain ⟨g,s'⟩ := h.valid p b u f step
  exact ⟨g.injective bl bu s' w,fun _ => g.high⟩

end Data
end

end
end EPI.Moment.Rotation.LowerTest
