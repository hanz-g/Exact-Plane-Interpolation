import EPIPaperIEffectiveTargets

/-! Two angular caps and affine comparison formulas -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! Linear comparisons for the two slopes and a tangent bound on the speed -/
variable {a b e z τ σ D : ℝ}

/-- Raw real variables before any choice of loss estimates. -/
structure Offset (a b e z τ σ D : ℝ) : Prop where
  nominal : D = e+(9-z*τ^2)*(a-1)/2
  ratio : τ*a=b
  slope : σ=τ-z*τ^2

namespace Offset

theorem sigma (x : Offset a b e z τ σ D) (u : ℝ) :
    (a-1)*(σ-u) = b-(9+u)*a-2*e+9+2*D-τ+u := by
  rw [x.slope,x.nominal,← x.ratio]
  ring

theorem sum (x : Offset a b e z τ σ D) :
    a*(τ+σ) = 2*b-9*a-2*e+9+2*D-τ+σ := by
  linarith only [x.sigma 0,x.ratio]

theorem speed (x : Offset a b e z τ σ D) (c p : ℝ) :
    a*τ^2*(c-z) = 2*c*p*b-(9+c*p^2)*a-2*e+
      9+2*D-τ+σ+c*a*(τ-p)^2 := by
  rw [x.slope,x.nominal,← x.ratio]
  ring

theorem bracket (x : Offset a b e z τ σ D)
    (a1 : 1 < a) (p : 2.37 ≤ τ) (q : τ ≤ 2.412)
    (l : 0.74099999 < D) (u : D ≤ 0.838)
    {s t : ℝ}
    (f : 0 < b-(9+s)*a-2*e+9+2*0.74099999-2.412+s)
    (g : b-(9+t)*a-2*e+9+2*0.838-2.37+t < 0) :
    s < σ ∧ σ < t := by
  have h := sub_pos.mpr a1
  constructor
  · apply (mul_lt_mul_iff_right₀ h).mp
    linarith only [x.sigma s,l,q,f]
  apply (mul_lt_mul_iff_right₀ h).mp
  linarith only [x.sigma t,u,p,g]

theorem velocity (x : Offset a b e z τ σ D)
    (a1 : 1 < a) (p : 2.37 ≤ τ) (q : τ ≤ 2.412)
    (l : 0.74099999 < D) (u : D ≤ 0.838)
    {s t : ℝ} (i : s < σ) (j : σ < t)
    (w : 2*b-9*a-2*e+9+2*0.838-2.37+t < 2.472*a)
    (f : 2*0.404*2.391*b-(9+0.404*2.391^2)*a-2*e+9+2*0.838-2.37+t+
      0.404*a*0.021^2 < 0)
    (g : 0 < 2*0.4151*2.391*b-(9+0.4151*2.391^2)*a-2*e+
      9+2*0.74099999-2.412+s) :
    τ+σ < 2.472 ∧ 0.404 < z ∧ z < 0.4151 := by
  have ac : 0 < a := by linarith only [a1]
  have tc : 0 < τ := by linarith only [p]
  have bnd : (τ-2.391)^2 ≤ 0.021^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q)]
  have m : 0 < a*τ^2 := by positivity
  refine ⟨(mul_lt_mul_iff_right₀ ac).mp ?_,(mul_lt_mul_iff_right₀ m).mp ?_,
    (mul_lt_mul_iff_right₀ m).mp ?_⟩
  · linarith only [x.sum,p,u,j,w]
  · linarith only [x.speed 0.404 2.391,p,u,j,f,mul_le_mul_of_nonneg_left bnd ac.le]
  linarith only [x.speed 0.4151 2.391,q,l,i,g,mul_nonneg ac.le (sq_nonneg (τ-2.391))]

end Offset
end

section
/-! Physical coordinates in the strip, with a one-sided omission in the first row -/
namespace Row

def α : Row → ℝ
  | all => 0.000003001
  | large => 0.000426

def β : Row → ℝ
  | all => 0.000003001
  | large => 0.000348

def c₀ : Row → ℝ
  | all => 0.15
  | large => 1.31

def cap (j : Row) (s k : ℝ) :=
  if j = large then (5.63:ℝ) else if 12 < k then 5.56 else if s < 0 then 5.65 else 5.70

def keep (j : Row) (s k : ℝ) : Prop := j = large ∨ k ≤ 29 ∨ 0 ≤ s

end Row

structure Site where
  M : ℝ
  d : ℝ
  t : ℝ
  s : ℝ
  k : ℝ

namespace Site

variable (x : Site)

def a := (x.s+45*x.M-14*x.d+5*x.t/3-3*x.k)/19
def b := (97*x.d-305*x.M-11*x.s-55*x.t/3+14*x.k)/19
def ell := (75*x.d-237*x.M-4*x.s-x.t/3+12*x.k)/19
def e := 67*x.d-212*x.M-2*x.t
def N := 10*x.M-3*x.d
def old := 19*x.M-6*x.d-x.t
def tf := 14*x.ell+4*x.s-11*x.k
def ts := 3*x.ell-x.k

theorem identities : x.N-11*x.a-x.b=x.k ∧ x.e+9*x.a-x.b=x.tf ∧
    x.b-x.a-x.old=x.ts ∧ 3*x.N-14*x.a-3*x.b=x.s+45*x.M-14*x.d+5*x.t/3 := by
  unfold N a b e tf old ts ell
  exact ⟨by ring,by ring,by ring,by ring⟩

end Site

structure Box (j : Row) (x : Site) : Prop where
  scale : j.mean ≤ x.M
  degree : 3.16227766016*x.M ≤ x.d ∧
    x.d ≤ 3.16227766017*x.M+0.163+j.v*x.M/(2*3.16227766016)
  mark : -j.α*x.M ≤ x.t ∧ x.t ≤ j.β*x.M
  lattice : -28 ≤ x.s ∧ x.s ≤ 37+j.B*x.M
  residue : 0 ≤ x.k ∧ x.k ≤ 37

structure Size (x : Site) : Prop where
  ell : 0.0089*x.M < x.ell ∧ x.ell < 0.0093*x.M
  small : -0.045*x.ell < x.s ∧ x.s < 0.045*x.ell
  fast : 0.038*x.M < x.a ∧ x.a < 0.039*x.M
  slow : 0.0905*x.M < x.b ∧ x.b < 0.093*x.M
  ratio : 2.37*x.a < x.b ∧ x.b < 2.412*x.a
  relative : x.a < 4.31*x.ell ∧ 9.7*x.ell < x.b ∧ x.b < 10.6*x.ell
  top : 13*x.ell < x.tf
  avoid : 0.21*x.M < x.N+11*x.old-6*x.b
end

end
end EPI.Mixed.Effective
