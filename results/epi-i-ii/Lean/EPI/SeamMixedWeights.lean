import EPI.SeamMixedEvaluate

/-! At most one branch factor can vanish modulo a prime. At least one omitted-pair product is a unit locally. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}
variable {I : Ideal A} {r s : Branch}

theorem bracket {x y : Fin 2 → K} (d : wedge x y ≠ 0)
    (p : IsCoprime (u 0) (u 1)) (l : I.IsPrime) (g : aeval u (vanishAt x) ∈ I)
    (h : aeval u (vanishAt y) ∈ I) : False := by
  obtain ⟨v,w,p⟩ := p
  let f := algebraMap K A
  let c (z : Fin 2 → K) := f (z 0)*v + f (z 1)*w
  have a := I.sub_mem (I.mul_mem_left (c x) h) (I.mul_mem_left (c y) g)
  have t : c x * aeval u (vanishAt y) - c y * aeval u (vanishAt x) = f (wedge x y) := by
    simp only [c,f,wedge,vanishAt,map_sub,map_mul,aeval_C,aeval_X]
    linear_combination (algebraMap K A (x 0)*algebraMap K A (y 1) -
      algebraMap K A (x 1)*algebraMap K A (y 0)) * p
  exact Moments.unit_outside l ((isUnit_iff_ne_zero.mpr d).map f) (t ▸ a)

theorem branch_unique (e : FieldOfDefinition →+* K) (p : IsCoprime (u 0) (u 1))
    (l : I.IsPrime) (g : aeval u (vanishAt (branch (point e) r)) ∈ I)
    (h : aeval u (vanishAt (branch (point e) s)) ∈ I) : r = s :=
  Classical.byContradiction fun t => bracket ((branch_sep (opens e)).distinct r s t) p l g h

theorem some_weight (e : FieldOfDefinition →+* K) (p : IsCoprime (u 0) (u 1)) (l : I.IsPrime) :
    ∃ j, weight e j u ∉ I := by
  by_cases h : ∃ r, aeval u (vanishAt (branch (point e) r)) ∈ I
  · obtain ⟨r,g⟩ := h
    obtain ⟨j,t⟩ := reordered.2 r.1
    refine ⟨j,?_⟩
    rw [weight,Image.remainder,map_prod]
    apply Moments.avoid_product l
    intro s f v
    exact (rest_iff _ _).mp f ((congrArg Prod.fst (branch_unique e p l v g)).trans t.symm)
  refine ⟨0,?_⟩
  rw [weight,Image.remainder,map_prod]
  exact Moments.avoid_product l (fun s _ v => h ⟨s,v⟩)
end
end EPI.Incidence.Coble.MixedInverse
