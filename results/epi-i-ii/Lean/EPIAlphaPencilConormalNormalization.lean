import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

/-! Native conormal row normalization for the original quadratic-pencil
construction. The proportionality is an explicit required hypothesis:
it is NOT inferred from the finite marked branches. -/
namespace EPI.AlphaPencilConormalNormalization
set_option autoImplicit false
universe u v
variable {A : Type u} [CommRing A]

theorem equal_of_unimodular_pair_mul {a b r s x y : A}
    (h : x*a+y*b=1) (ha : r*a=s*a) (hb : r*b=s*b) : r=s := by
  calc
    r = r*(x*a+y*b) := by rw [h,mul_one]
    _ = x*(r*a)+y*(r*b) := by ring
    _ = x*(s*a)+y*(s*b) := by rw [ha,hb]
    _ = s*(x*a+y*b) := by ring
    _ = s := by rw [h,mul_one]

theorem exists_unique_unit_of_unimodular_proportional_pairs
    (a b c d x y z w : A)
    (h₀ : x*c+y*d=1) (h₁ : z*a+w*b=1) (hcross : a*d=b*c) :
    ∃! u : Aˣ, a=(u:A)*c ∧ b=(u:A)*d := by
  let t := x*a+y*b
  have hc : t*c=a := by
    calc
      t*c = x*a*c+y*(b*c) := by dsimp [t]; ring
      _ = x*a*c+y*(a*d) := by rw [←hcross]
      _ = a*(x*c+y*d) := by ring
      _ = a := by rw [h₀,mul_one]
  have hd : t*d=b := by
    calc
      t*d = x*(a*d)+y*b*d := by dsimp [t]; ring
      _ = x*(b*c)+y*b*d := by rw [hcross]
      _ = b*(x*c+y*d) := by ring
      _ = b := by rw [h₀,mul_one]
  let v := z*c+w*d
  have hv : t*v=1 := by
    calc
      t*v = z*(t*c)+w*(t*d) := by dsimp [v]; ring
      _ = 1 := by rw [hc,hd,h₁]
  let u : Aˣ := ⟨t,v,hv,(mul_comm v t).trans hv⟩
  refine ⟨u,⟨hc.symm,hd.symm⟩,?_⟩
  intro r hr
  apply Units.ext
  exact equal_of_unimodular_pair_mul h₀
    (hr.1.symm.trans hc.symm) (hr.2.symm.trans hd.symm)

variable {M : Type v} [AddCommGroup M] [Module A M]

/-- Given one literal pair of conormal class sections and the actual
coefficient pair of tau in those sections, normalize by the unique unit.
This statement does not assert that the required cross identity holds
on the original family. -/
theorem exists_unique_normalizing_unit_for_tau
    (L R : M) (τ : M) (a b c d x y z w : A)
    (hτ : τ = a • L + b • R)
    (h₀ : x*c+y*d=1) (h₁ : z*a+w*b=1) (hcross : a*d=b*c) :
    ∃ u : Aˣ, (a=(u:A)*c ∧ b=(u:A)*d) ∧
      τ = c • ((u:A) • L) + d • ((u:A) • R) := by
  obtain ⟨u,hu,_⟩ := exists_unique_unit_of_unimodular_proportional_pairs
    a b c d x y z w h₀ h₁ hcross
  refine ⟨u,hu,?_⟩
  calc
    τ = a • L + b • R := hτ
    _ = ((u:A)*c) • L + ((u:A)*d) • R := by rw [←hu.1,←hu.2]
    _ = c • ((u:A) • L) + d • ((u:A) • R) := by
      rw [mul_comm (u:A) c,mul_comm (u:A) d,mul_smul,mul_smul]

/-- If the two normalized rows have a common scalar transition, comparing the
coefficients of the same τ in the two frames identifies that scalar with
the line transition. Injectivity expresses uniqueness of the local
conormal coordinates. -/
theorem common_transition_eq_named_of_tau
    (L R L' R' : M) (τ : M) (a b c d r s x y : A)
    (hBasis : Function.Injective (fun p : A×A => p.1 • L + p.2 • R))
    (hL : L'=s • L) (hR : R'=s • R)
    (hτ : τ = a • L + b • R)
    (hτ' : τ = c • L' + d • R')
    (ha : a=r*c) (hb : b=r*d) (h : x*c+y*d=1) : s=r := by
  have hh : (fun p : A×A => p.1 • L + p.2 • R) (a,b) =
      (fun p : A×A => p.1 • L + p.2 • R) (c*s,d*s) := by
    calc
      a • L + b • R = τ := hτ.symm
      _ = c • L' + d • R' := hτ'
      _ = (c*s) • L + (d*s) • R := by rw [hL,hR,mul_smul,mul_smul]
  have hc : a=c*s := congrArg Prod.fst (hBasis hh)
  have hd : b=d*s := congrArg Prod.snd (hBasis hh)
  exact equal_of_unimodular_pair_mul h
    ((mul_comm s c).trans (hc.symm.trans ha))
    ((mul_comm s d).trans (hd.symm.trans hb))

section PencilChart

/-- Coefficients of the actual printed pencil on X≠0:
tau pair proportional to (-(1+2*y²),y) in row order (L,R). -/
theorem original_pencil_x_chart_unimodular (y : A) :
    (-1:A)*(-(1+2*y^2)) + (-2*y)*y=1 := by ring

/-- On Y≠0 the coefficients are (-(x²+2),x). -/
theorem original_pencil_y_chart_unimodular (x e : A) (he : e*2=1) :
    (-e)*(-(x^2+2)) + (-e*x)*x=1 := by
  calc
    _ = e*2 := by ring
    _ = 1 := he

end PencilChart
end EPI.AlphaPencilConormalNormalization
