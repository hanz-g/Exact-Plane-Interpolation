import EPI.QuartetArcs

/-! The full labelled Hasse matrix on a chart, grouped by centers.
The row family for each direction comes from the same formal point. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap Filter
namespace Cluster
variable {A X V I J : Type*} [CommRing A] [Algebra K A] [CharZero K]
  [AddCommGroup V] [Module K V]
  (T₀ : Frame K A) (ev : X → A →ₐ[K] K) (D : V →ₗ[K] A)
  (u : J ⊕ I → X) (n : J → ℕ) (q : I → Cluster K)
  (r : ∀ i, Motion (q i)) (s : I → Scale K)

def singles := chartJets T₀ ev D n (u ∘ Sum.inl : J → X)
def outer := fun i : I => chartSymbol T₀ ev D (u (.inr i))
def totalWeight (l : Labels J I) : ℕ :=
  match l with
  | .inl j => n j
  | .inr (i,k) => (q i).v.w k

def grouped (x : Labels J I → X) :=
  (chartJets T₀ ev D n (x ∘ Sum.inl : J → X)).prod
    (LinearMap.pi fun i => chartJets T₀ ev D (q i).v.w (fun k => x (.inr (i,k))))

omit [CharZero K] in
theorem grouped_kernel (x : Labels J I → X) :
    ker (grouped T₀ ev D n q x) = ker (chartJets T₀ ev D (totalWeight n q) x) := by
  ext v
  rw [grouped,LinearMap.ker_prod,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · rintro ⟨a,b⟩
    funext l
    rcases l with j|⟨i,k⟩
    · exact congrFun a j
    · exact congrFun (congrFun b i) k
  · intro h
    exact ⟨funext fun j => congrFun h (.inl j),
      funext fun i => funext fun k => congrFun h (.inr (i,k))⟩

variable [Fintype J] [Fintype I]

theorem grouped_regular (v : V) :
    vectorArc ev (arcs T₀ ev u q r s) (fun x => grouped T₀ ev D n q x v)
      (fun d => unshifted (singles T₀ ev D u n) q (outer T₀ ev D u) r s d v) := by
  apply regular_pair
  · exact regular_fixed T₀ ev D n (arcs T₀ ev u q r s) Sum.inl (u ∘ Sum.inl) (fun _ => rfl) v
  · apply regular_arc_pi
    intro i
    exact regular_moving T₀ ev D (q i).v.w (arcs T₀ ev u q r s) (fun k => Sum.inr (i,k)) (s i)
      (u (.inr i)) (r i).points (fun _ => rfl) v

end Cluster

end
end EPI.Quartet
