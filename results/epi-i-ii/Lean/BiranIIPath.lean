import BiranIIMinor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod

/-! A polynomial path of linear equations has generic nullity bounded
    above by its special nullity. No semicontinuity axiom is used. -/
namespace BiranII
open Module Polynomial Filter LinearMap
noncomputable section
variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup V] [Module K V]

def polyPath (f : K → W) : Prop :=
  ∀ c : W →ₗ[K] K, ∃ p : K[X], ∀ t, p.eval t = c (f t)

theorem path_const (w : W) : polyPath (K := K) (fun _ => w) := by
  intro c
  exact ⟨C (c w),fun t => eval_C⟩

theorem path_map {f : K → V} (h : polyPath f) (l : V →ₗ[K] W) :
    polyPath (fun t => l (f t)) := fun c => h (c.comp l)

theorem path_add {f g : K → W} (hf : polyPath f) (hg : polyPath g) :
    polyPath (fun t => f t + g t) := by
  intro c
  obtain ⟨p,hp⟩ := hf c
  obtain ⟨q,hq⟩ := hg c
  exact ⟨p+q,fun t => by rw [eval_add, hp, hq, map_add]⟩

theorem path_scale {f : K → W} (hf : polyPath f) (n : ℕ) :
    polyPath (fun t => t^n • f t) := by
  intro c
  obtain ⟨p,hp⟩ := hf c
  exact ⟨X^n * p,fun t => by simp only [eval_mul, eval_pow, eval_X, hp, map_smul, smul_eq_mul]⟩

theorem path_sum {ι : Type*} [Fintype ι] {f : ι → K → W}
    (h : ∀ i, polyPath (f i)) : polyPath (fun t => ∑ i, f i t) := by
  intro c
  choose p hp using fun i => h i c
  refine ⟨∑ i, p i, fun t => ?_⟩
  change (evalRingHom t) (∑ i, p i) = _
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => hp i t)

theorem path_prod {f : K → V} {g : K → W} (hf : polyPath f) (hg : polyPath g) :
    polyPath (fun t => (f t,g t)) := by
  simpa using path_add (path_map hf (inl K V W)) (path_map hg (inr K V W))

theorem path_pi {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    {f : K → ∀ i, Y i} (h : ∀ i, polyPath (fun t => f t i)) : polyPath f := by
  classical
  have g := path_sum (f := fun i t => single K Y i (f t i))
    (fun i => path_map (h i) (single K Y i))
  simpa only [single_apply, Finset.univ_sum_single] using g

variable [FiniteDimensional K V]

theorem path_rank (F : K → V →ₗ[K] W) (h : ∀ x, polyPath (fun t => F t x))
    {m : ℕ} (x : Fin m → V) (c : Fin m → W →ₗ[K] K)
    (h0 : ∀ i j, c i (F 0 (x j)) = if i = j then 1 else 0) :
    ∀ᶠ t : K in cofinite, m ≤ finrank K (range (F t)) := by
  choose P hP using fun j i => h (x j) (c i)
  have he : ∀ i j, (P j i).eval 0 = if i = j then 1 else 0 := by
    intro i j
    rw [hP, h0]
  refine (eventually_minor P _root_.id he).mono ?_
  intro t ht
  let w : Fin m → range (F t) := fun j => ⟨F t (x j),mem_range_self _ _⟩
  let e := (LinearMap.pi c).comp (range (F t)).subtype
  have eq : e ∘ w = fun j => evaluatedColumn (P j) t := by
    funext j i
    exact (hP j i t).symm
  have hw : LinearIndependent K w := LinearIndependent.of_comp e (eq.symm ▸ ht)
  simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank

theorem generic_ker_bound (F : K → V →ₗ[K] W) (h : ∀ x, polyPath (fun t => F t x)) :
    ∀ᶠ t : K in cofinite, finrank K (ker (F t)) ≤ finrank K (ker (F 0)) := by
  let R := range (F 0)
  let b := Module.finBasis K R
  obtain ⟨l,hl⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  choose x hx using (fun j => (b j).property : ∀ j, ∃ v, F 0 v = (b j).val)
  have h0 : ∀ i j, ((b.coord i).comp l) (F 0 (x j)) = if i = j then 1 else 0 := by
    intro i j
    have e : l (b j).val = b j := LinearMap.congr_fun hl (b j)
    rw [hx, LinearMap.comp_apply, e, b.coord_apply, b.repr_self_apply]
    simp [eq_comm]
  refine (path_rank F h x _ h0).mono ?_
  intro t ht
  have a := (F t).finrank_range_add_finrank_ker
  have b0 := (F 0).finrank_range_add_finrank_ker
  change finrank K (range (F 0)) ≤ _ at ht
  omega

end
end BiranII
