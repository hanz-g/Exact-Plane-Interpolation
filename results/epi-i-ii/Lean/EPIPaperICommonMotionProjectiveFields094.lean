import EPIPaperICommonMotionFieldEvaluation094

/-! I 2.6. Projective vector fields from the actual Euler components. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}
open EPI.Incidence.NormalDirections
open TauCeti.AlgebraicGeometry
open TauCeti.SymmetricAlgebra

section
/-! Paper I, Proposition 2.6. Global fields of the matrix units in homogeneous coordinates. -/
variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M]
  {n : ℕ} (b : Module.Basis (Fin (n+1)) K M)

variable (a i l j : Fin (n+1))

/-- The Euler components for the elementary matrix in row i,
column l. These are globally defined maps even for rows changing
the denominator of the affine chart. -/
def elementary : ((Scheme.relativeDifferentials K (Proj (homogeneousSubmodule K M))) : ((Proj (homogeneousSubmodule K M))).Modules) ⟶ unitLine ((Proj (homogeneousSubmodule K M))) :=
  coordinate b i ≫ evaluation b l

theorem elementary_output {W : ((Proj (homogeneousSubmodule K M))).Opens} (w : IsAffineOpen W) (h : W ≤ chart b a) :
    fieldOutput K (elementary b i l) W (ratio b a j h) =
      coefficient a i j (ratio b a j h) * ratio b a l h := by
  let r := ratio b a j h
  have e := (coordinate_app b a w h i ((exteriorD K (Proj (homogeneousSubmodule K M))) r)).trans (axis_ratio b a w h i j)
  refine (congrArg ((evaluation b l).app W) e).trans ?_
  exact evaluation_unit b a w h l _

def ratioGerm (x : (Proj (homogeneousSubmodule K M))) (h : x ∈ chart b a) : ((Proj (homogeneousSubmodule K M))).presheaf.stalk x :=
  ((Proj (homogeneousSubmodule K M))).presheaf.germ (chart b a) x h (ratio b a j le_rfl)

theorem elementary_value (x : (Proj (homogeneousSubmodule K M))) (h : x ∈ chart b a) :
    atGerm (elementary b i l) x (infinitesimal x K (ratioGerm b a j x h)) =
      ((if i = j then 1 else 0) - ratioGerm b a j x h * (if i = a then 1 else 0)) *
        ratioGerm b a l x h := by
  refine (atGerm_of_output K (elementary b i l) x _ h _ _
    (elementary_output b a i l j (isAffineOpen_chart b a) le_rfl)).trans ?_
  unfold coefficient ratioGerm
  split_ifs <;> simp only [map_sub,map_mul,map_one,map_zero]
end

section
/-! Paper I, Proposition 2.6. The projective velocity obtained by summing the elementary fields. -/
variable {K : Type u} [Field K] {I : Type*} [Fintype I] [DecidableEq I]
  (D : Module.End K (I → K)) (p : I → K)

theorem row_value (i : I) :
    (∑ l, D (Pi.single l 1) i * p l) = D p i := by
  have e : (∑ l, p l • (Pi.single l (1:K) : I → K)) = p := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  refine Eq.trans ?_ (congrArg (fun t => D t i) e)
  rw [map_sum,Finset.sum_apply]
  simp only [_root_.map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem matrix_value (a j : I) :
    (∑ i, ∑ l, D (Pi.single l 1) i *
        (((if i = j then 1 else 0) - p j * (if i = a then 1 else 0)) * p l)) =
      D p j - p j * D p a := by
  have row (i : I) (r : K) :
      (∑ l, D (Pi.single l 1) i * (r * p l)) = r * D p i := by
    rw [← row_value D p i,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
  simp_rw [row,sub_mul,mul_assoc]
  rw [Finset.sum_sub_distrib]
  simp
end

section
/-! Paper I, Proposition 2.6. Projective velocities over every point of the exceptional line. -/
variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M]
  {n : ℕ} (b : Module.Basis (Fin (n+1)) K M)

variable (D : Module.End K (Fin (n+1) → K))

def matrixField : ((Scheme.relativeDifferentials K (Proj (homogeneousSubmodule K M))) : ((Proj (homogeneousSubmodule K M))).Modules) ⟶ unitLine ((Proj (homogeneousSubmodule K M))) :=
  ∑ i, ∑ l, scaleField (elementary b i l) K (D (Pi.single l 1) i)

/-- Evaluation at a centre is compatible with arbitrary extension of
its residue field, including the generic point of the exceptional curve. -/
theorem matrixField_value (a j : Fin (n+1)) (x : (Proj (homogeneousSubmodule K M))) (h : x ∈ chart b a)
    {R : Type u} [CommRing R] [Algebra K R] (φ : ((Proj (homogeneousSubmodule K M))).presheaf.stalk x →+* R)
    (φK : ∀ c : K, φ (algebraMap K (((Proj (homogeneousSubmodule K M))).presheaf.stalk x) c) = algebraMap K R c)
    (p : Fin (n+1) → K)
    (φp : ∀ k, φ (ratioGerm b a k x h) = algebraMap K R (p k)) :
    φ (atGerm (matrixField b D) x (infinitesimal x K (ratioGerm b a j x h))) =
      algebraMap K R (D p j - p j * D p a) := by
  rw [matrixField,atGerm_sum,map_sum,← matrix_value D p,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atGerm_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [atGerm_scale,elementary_value]
  split_ifs <;> simp only [map_mul,map_sub,φK,φp,map_zero,map_one]
end

end
end EPI.Incidence.PlaneMotion
