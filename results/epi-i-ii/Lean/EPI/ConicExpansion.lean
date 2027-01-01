import EPI.ConicComplete

/-! Simultaneous polar factors for every residual binary form. Each
vector y depends on the pencil alone. Its paired functional is an
initial Hasse jet at the free direction. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

open Finset
variable {e n : ℕ}

def slots (m e : ℕ) (i : Fin m) : Fin (degree e m+1) := i.castLE (by unfold degree;omega)

def initialJet (p : K) (f : forms K (degree e m)) (i : Fin m) :=
  shift p _ (coordinates K _ f) (slots m e i)

namespace Seed
variable (s : Seed K e) {p : K}

theorem reconstruct [Infinite K] (a : s.X = axis p) (b : s.Y = MvPolynomial.X 1)
    (f : forms K (degree e m)) :
    ∑ i, shift p _ (coordinates K _ f) i • s.mono m i.val = f.val := by
  apply Eq.trans _ (shifted_form p f)
  refine sum_congr rfl fun i _ => ?_
  rw [mono,a,b,monomialAt,show i.rev.val = degree e m - i.val by simp [Fin.rev]]

theorem expansion [Infinite K] (a : s.X = axis p) (b : s.Y = MvPolynomial.X 1) (m : ℕ) :
    ∃ y : Fin m → K → R K,
      (∀ i, Family (y i)) ∧
      (∀ i, y i 0 = ((s.unit 0)⁻¹)^(m-i.val) • s.limit m i.val) ∧
      ∀ f : forms K (degree e m), ∃ w : K → R K, Family w ∧
        ∀ᶠ t in cofinite, Lift (s.a t) (s.b t) (s.c t) (s.d t) e m f.val
          (termsAt m y (initialJet (m:=m) (e:=e) p f) t + w t) := by
  choose y r l z using fun i : Fin (degree e m+1) =>
    s.lift_pole m i.val (Nat.le_of_lt_succ i.isLt)
  refine ⟨fun i => y (slots m e i),fun i => r _,fun i => z _ i.isLt,fun f => ?_⟩
  let c := shift p _ (coordinates K _ f)
  let w := fun t => ∑ i : Fin (degree e m+1) with ¬i.val < m, c i • y i t
  have h : Family w := Family.sum _ (x:=fun t i => c i • y i t)
    (fun i => Family.scale (regular_const _) (r i))
  refine ⟨w,h,?_⟩
  filter_upwards [eventually_all.mpr l] with t ht
  have g := lift_sum univ _ _ (fun i => (ht i).smul (c i))
  rw [split_sum (by unfold degree;omega : m ≤ degree e m+1)] at g
  have q : ∑ i, c i • s.mono m i.val = f.val := s.reconstruct a b f
  rw [q] at g
  exact g

end Seed

end
end EPI.Quartet.Conic
