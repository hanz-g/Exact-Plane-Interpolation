import EPI.PolarSplit

/-! All labels use the same parameter. The extra rates are nonzero
away from zero, so any prescribed numbers of the first terms may be
selected while keeping the local polar expansions intact. -/
namespace EPI.Polar
open Matrix Module LinearMap
noncomputable section
set_option autoImplicit false

variable {J : Type*} [Fintype J] [DecidableEq J]

open Filter
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open EPI.Matching
variable {I : Type*} {x b : I → ℕ}
    {P : I → K → V →ₗ[K] W}
    {v : ∀ i, Fin (b i) → K → W} {f : ∀ i, Fin (b i) → K → Dual K V}

def Expanded (P : I → K → V →ₗ[K] W) (v : ∀ i, Fin (b i) → K → W)
    (f : ∀ i, Fin (b i) → K → Dual K V) : Prop :=
  ∀ i, Witness (P i) (fun j : Fin (b i) => b i - j.val) (v i) (f i)

def orders (x : I → ℕ) (j : Slots x) := x j.1 - j.2.val

def selected {Z : Type*} (h : x ≤ b) (v : ∀ i, Fin (b i) → Z) (j : Slots x) :=
  v j.1 (j.2.castLE (h j.1))

variable [Fintype I]

def scaled (x b : I → ℕ) (P : I → K → V →ₗ[K] W) (t : K) :=
  ∑ i, (t^(b i-x i)) • (P i t)

theorem Expanded.normalize (e : Expanded P v f) (l : x ≤ b) :
    Witness (scaled x b P) (orders x) (selected l v) (selected l f) := by
  refine ⟨fun j => Nat.sub_pos_of_lt j.2.isLt,
    fun j c => (e j.1).left (j.2.castLE (l j.1)) c,
    fun j y => (e j.1).right (j.2.castLE (l j.1)) y,?_⟩
  intro c y
  choose h r e' using fun i => one_label (K:=K)
    (v:=fun j t => c (v i j t)) (f:=fun j t => f i j t y)
    (y:=fun t => c (P i t y)) (l i)
    (fun j => (e i).left j c) (fun j => (e i).right j y) ((e i).remainder c y)
  refine ⟨_,regular_sum Finset.univ (fun t i => h i t) r,?_⟩
  filter_upwards [eventually_all.mpr e'] with t ht
  unfold scaled
  rw [LinearMap.sum_apply,map_sum,Fintype.sum_sigma,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply,map_smul,smul_eq_mul]
  exact ht i

theorem Expanded.bound [FiniteDimensional K V] (e : Expanded P v f) (l : x ≤ b)
    (hv : LinearIndependent K (fun j => selected l v j 0))
    (hf : LinearIndependent K (fun j => selected l f j 0)) :
    ∀ᶠ t in cofinite, (∑ i, x i) ≤ finrank K (range (scaled x b P t)) := by
  classical
  simpa only [Slots,Fintype.card_sigma,Fintype.card_fin] using
    (e.normalize l).rank hv hf

end
end EPI.Polar
