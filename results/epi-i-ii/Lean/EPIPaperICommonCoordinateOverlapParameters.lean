import EPIPaperICommonCoordinateEvaluationOnOpen
import EPIPaperICommonCoordinateLaurentPoint

/-! I, §7.1. Principal overlaps supplying the finite and reciprocal coarse parameters. -/

namespace EPI.FastChain.Coordinate
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open IsLocalRing Polynomial
universe u
variable {K : Type u} [Field K] {R Z : Scheme.{u}}
    {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R}

section
/-! I, §7.1. A principal subopen for each branch, also avoiding the marked point. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
open Pole FirstRank
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {N : Z.Opens} {β : Γ(Z,N) →+* PowerSeries K} {A : Chart D}
    {φ : K[X] →+* LaurentSeries K}

structure ChartOverlap (A : Chart D) (β : Γ(Z,N) →+* PowerSeries K)
    (φ : K[X] →+* LaurentSeries K) where
  n : IsAffineOpen N
  t : Γ(Z,N)
  nonzero : β t ≠ 0
  W : Z.Opens
  j : W ⟶ D.O
  k : W ⟶ N
  eq : W = Z.basicOpen t
  coord : W ≤ Z.basicOpen (A.poly X)
  γ : Γ(Z,W) →+* LaurentSeries K
  local_read : ∀ a, γ (baseMap k a) = seriesIn K (β a)
  ordinary : ∀ a, γ (baseMap j (A.poly a)) = φ a

theorem chart_overlap (n : IsAffineOpen N)
    {f : Spec (.of (PowerSeries K)) ⟶ Z} (h : f (closedPoint (PowerSeries K)) ∈ N)
    (i : Function.Injective φ)
    (e : genericArc f = Spec.map (CommRingCat.ofHom φ) ≫ A.j ≫ D.ν) :
    Nonempty (ChartOverlap A (Completion.read f h) φ) := by
  let y := genericArc f
  let x := y (closedPoint (LaurentSeries K))
  obtain ⟨u,r⟩ := A.on_generic i e
  have v : x ∈ N := Completion.inside f h (x:=
    Spec.map (CommRingCat.ofHom (seriesIn K)) (closedPoint (LaurentSeries K))) trivial
  have d : x ∈ Z.basicOpen (A.poly X) :=
    (read_mem u _).mpr (by rw [r];exact fun c => X_ne_zero (i (c.trans (map_zero _).symm)))
  obtain ⟨t,s,m⟩ := n.exists_basicOpen_le ⟨x,d⟩ v
  let k := homOfLE (Z.basicOpen_le t)
  let j := homOfLE (s.trans (Z.basicOpen_le (A.poly X)))
  have w (a : Γ(Z,N)) : Completion.read y v a = seriesIn K (Completion.read f h a) :=
    Completion.read_base f (seriesIn K) h v a
  refine ⟨⟨n,t,?_,_,j,k,rfl,s,Completion.read y m,?_,?_⟩⟩
  · intro a
    apply (read_mem v t).mp m
    rw [w,a,map_zero]
  · intro a
    exact (read_res k m a).trans (w a)
  intro a
  exact (read_res j m _).trans (r a)
end

section
/-! I, §7.1. The same four parameter tests on the ordinary open after clearing denominators. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
open Pole FirstRank
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {N : Z.Opens} {β : Γ(Z,N) →+* PowerSeries K} {A : Chart D}
    {φ : K[X] →+* LaurentSeries K}
namespace ChartOverlap

theorem clear (d : ChartOverlap A β φ) (r : K[X]) (w : PowerSeries K)
    (h : φ r = seriesIn K w) :
    Bare d.k β (coordinate (toMark d.j A.α) r) w :=
  of_laurent d.n d.k d.eq d.nonzero d.local_read ((d.ordinary r).trans h)

theorem finite {a : K} (d : ChartOverlap A β (taylorMap a)) (r : K[X]) :
    Bare d.k β (coordinate (toMark d.j A.α) r) (atPoint a r) := d.clear r _ rfl

theorem constants (d : ChartOverlap A β (reverseMap K one_ne_zero)) (c : K) :
    Bare d.k β (coordinate (toMark d.j A.α) (C c)) (PowerSeries.C c) := by
  apply d.clear
  exact (DFunLike.congr_fun (reciprocal_relation K).constants c).trans
    (congrArg (seriesIn K) (point_constant 0 c))

theorem infinite (d : ChartOverlap A β (reverseMap K one_ne_zero)) :
    ∃ y, y * coordinate (toMark d.j A.α) X = 1 ∧ Bare d.k β y PowerSeries.X := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv'.mp (unit_res d.j _ d.coord)
  refine ⟨y,hy,of_laurent d.n d.k d.eq d.nonzero d.local_read ?_⟩
  have u := congrArg d.γ hy
  rw [map_mul,d.ordinary,map_one] at u
  have s : taylorMap (0:K) X = seriesIn K PowerSeries.X :=
    congrArg (seriesIn K) (by simpa using atPoint_parameter (0:K))
  rw [← s]
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one u)
    (u.trans (reciprocal_relation K).inverse.symm)

end ChartOverlap
end

end
end EPI.FastChain.Coordinate
