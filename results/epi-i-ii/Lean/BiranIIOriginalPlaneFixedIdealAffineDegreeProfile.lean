import BiranIIOriginalPlaneFixedIdealHomogeneousMulCut
import BiranIIOriginalPlaneLinearInfinity
import BiranIIOriginalPlaneInfinityDehom
import EPI.EndpointRows
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The exact affine degree filter of the original native homogeneous
fixed-ideal sections. The single normalized line at infinity is the
one avoiding the support of that actual ideal. The true native
multiplication/cut and exact homogeneous dehomogenization prove the
paper's strict top-row growth property, with no new ideal or marks. -/
namespace BiranII.OriginalPlaneFixedIdealHomogeneous
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame
open BiranII.OriginalPlaneLinearInfinity BiranII.OriginalPlaneInfinityDehom
open EPI.Endpoint EPI.Leading
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

def originalPlaneFixedIdealDehom (k : Type u) [Field k] (c : k) (d : ℕ) :
    planeGrading k d →ₗ[k] MvPolynomial (Fin 2) k :=
  (originalPlaneInfinityDehom k c).toLinearMap.comp (planeGrading k d).subtype

def originalPlaneFixedIdealAffineForms (k : Type u) [Field k]
    (K : (Proj (planeGrading k)).IdealSheafData) (c : k) :
    ℕ → Submodule k (MvPolynomial (Fin 2) k)
  | 0 => ⊥
  | d+1 => (originalPlaneFixedIdealForms k K d).map
      (originalPlaneFixedIdealDehom k c d)

theorem actual_original_plane_fixed_ideal_affine_mem_succ
    (k : Type u) [Field k] (K : (Proj (planeGrading k)).IdealSheafData)
    (c : k) (d : ℕ) (p : MvPolynomial (Fin 2) k) :
    p ∈ originalPlaneFixedIdealAffineForms k K c (d+1) ↔
      ∃ f : planeGrading k d, f ∈ originalPlaneFixedIdealForms k K d ∧
        originalPlaneInfinityDehom k c f.val = p := by
  rfl

def originalPlaneFixedIdealAffineEquiv
    (k : Type u) [Field k] (K : (Proj (planeGrading k)).IdealSheafData)
    (c : k) (d : ℕ) :
    originalPlaneFixedIdealForms k K d ≃ₗ[k] originalPlaneFixedIdealAffineForms k K c (d+1) := by
  exact Submodule.equivMapOfInjective (originalPlaneFixedIdealDehom k c d) (by
    intro f g h
    apply Subtype.ext
    exact actual_original_plane_infinity_dehom_injOn k c d
      ((mem_homogeneousSubmodule _ _).mp f.property)
      ((mem_homogeneousSubmodule _ _).mp g.property) h)
    (originalPlaneFixedIdealForms k K d)

theorem actual_original_plane_fixed_ideal_affine_small
    (k : Type u) [Field k] (K : (Proj (planeGrading k)).IdealSheafData)
    (c : k) (d : ℕ) (p : MvPolynomial (Fin 2) k)
    (hp : p ∈ originalPlaneFixedIdealAffineForms k K c (d+1)) :
    p.totalDegree ≤ d := by
  obtain ⟨f,_hf,rfl⟩ := (actual_original_plane_fixed_ideal_affine_mem_succ k K c d p).mp hp
  exact actual_original_plane_infinity_dehom_bounded k c d f.val
    ((mem_homogeneousSubmodule _ _).mp f.property)

theorem actual_original_plane_fixed_ideal_affine_stable
    (k : Type u) [Field k] (K : (Proj (planeGrading k)).IdealSheafData)
    (c : k) (d : ℕ) (p : MvPolynomial (Fin 2) k)
    (hp : p ∈ originalPlaneFixedIdealAffineForms k K c (d+1)) (i : Fin 2) :
    X i * p ∈ originalPlaneFixedIdealAffineForms k K c (d+2) := by
  obtain ⟨f,hf,hEq⟩ := (actual_original_plane_fixed_ideal_affine_mem_succ k K c d p).mp hp
  let l : planeGrading k 1 := ⟨X i.succ,MvPolynomial.X_mem_homogeneousSubmodule i.succ⟩
  let g : planeGrading k (d+1) :=
    ⟨f.val*l.val,SetLike.mul_mem_graded f.property l.property⟩
  refine (actual_original_plane_fixed_ideal_affine_mem_succ k K c (d+1) _).mpr
    ⟨g,actual_original_plane_fixed_ideal_mul_stable k K d l f hf,?_⟩
  change originalPlaneInfinityDehom k c (f.val*X i.succ) = X i*p
  rw [map_mul,hEq,actual_original_plane_infinity_dehom_succ,mul_comm]

theorem actual_original_plane_fixed_ideal_affine_cut
    (k : Type u) [Field k] (K : (Proj (planeGrading k)).IdealSheafData)
    (c : k) (hSupport : (K.support : Set (Proj (planeGrading k))) ⊆
      Proj.basicOpen (planeGrading k) (originalPlaneLinearInfinityForm k c).val)
    (d : ℕ) (p : MvPolynomial (Fin 2) k) :
    p ∈ originalPlaneFixedIdealAffineForms k K c d ↔
      p ∈ originalPlaneFixedIdealAffineForms k K c (d+1) ∧ top d p = 0 := by
  let l := originalPlaneLinearInfinityForm k c
  have hL : originalPlaneInfinityDehom k c l.val = 1 :=
    actual_original_plane_infinity_dehom_line k c
  cases d with
  | zero =>
    change p ∈ (⊥ : Submodule k (MvPolynomial (Fin 2) k)) ↔
      p ∈ originalPlaneFixedIdealAffineForms k K c 1 ∧ top 0 p = 0
    constructor
    · intro hp
      have hp' := (Submodule.mem_bot k).mp hp
      subst p
      exact ⟨Submodule.zero_mem _,map_zero _⟩
    · rintro ⟨hp,htop⟩
      apply (Submodule.mem_bot k).mpr
      have hd := actual_original_plane_fixed_ideal_affine_small k K c 0 p hp
      have hComp : homogeneousComponent 0 p = p := by
        simpa only [Nat.zero_add,Finset.sum_range_one] using
          MvPolynomial.sum_homogeneousComponent_of_totalDegree_le hd
      exact hComp.symm.trans htop
  | succ d =>
    constructor
    · intro hp
      have hd := actual_original_plane_fixed_ideal_affine_small k K c d p hp
      obtain ⟨f,hf,hEq⟩ := (actual_original_plane_fixed_ideal_affine_mem_succ k K c d p).mp hp
      let g : planeGrading k (d+1) :=
        ⟨f.val*l.val,SetLike.mul_mem_graded f.property l.property⟩
      refine ⟨(actual_original_plane_fixed_ideal_affine_mem_succ k K c (d+1) _).mpr
        ⟨g,actual_original_plane_fixed_ideal_mul_stable k K d l f hf,?_⟩,?_⟩
      · change originalPlaneInfinityDehom k c (f.val*l.val) = p
        rw [map_mul,hEq,hL,mul_one]
      · exact homogeneousComponent_eq_zero (d+1) p (Nat.lt_succ_of_le hd)
    · rintro ⟨hp,htop⟩
      have hd := actual_original_plane_fixed_ideal_affine_small k K c (d+1) p hp
      have hd' := MvPolynomial.totalDegree_le_of_homogeneousComponent_eq_zero hd htop
      obtain ⟨f,hf,hEq⟩ := actual_original_plane_infinity_dehom_surj k c d p hd'
      let g : planeGrading k d := ⟨f,(mem_homogeneousSubmodule _ _).mpr hf⟩
      obtain ⟨q,hq,hQeq⟩ := (actual_original_plane_fixed_ideal_affine_mem_succ k K c (d+1) p).mp hp
      let g' : planeGrading k (d+1) :=
        ⟨g.val*l.val,SetLike.mul_mem_graded g.property l.property⟩
      have hG : g' = q := by
        apply Subtype.ext
        apply actual_original_plane_infinity_dehom_injOn k c (d+1)
          ((mem_homogeneousSubmodule _ _).mp g'.property)
          ((mem_homogeneousSubmodule _ _).mp q.property)
        change originalPlaneInfinityDehom k c (f*l.val) =
          originalPlaneInfinityDehom k c q.val
        rw [map_mul,hEq,hL,mul_one,hQeq]
      have hGmem : g' ∈ originalPlaneFixedIdealForms k K (d+1) := hG.symm ▸ hq
      have hg : g ∈ originalPlaneFixedIdealForms k K d :=
        (actual_original_plane_fixed_ideal_mul_cut k K d l g hSupport).mp hGmem
      exact (actual_original_plane_fixed_ideal_affine_mem_succ k K c d p).mpr ⟨g,hg,hEq⟩

theorem actual_original_plane_fixed_ideal_affine_filtered
    (k : Type u) [Field k] (K : (Proj (planeGrading k)).IdealSheafData)
    (c : k) (hSupport : (K.support : Set (Proj (planeGrading k))) ⊆
      Proj.basicOpen (planeGrading k) (originalPlaneLinearInfinityForm k c).val) :
    EPI.Endpoint.Filtered (originalPlaneFixedIdealAffineForms k K c) :=
  ⟨rfl,actual_original_plane_fixed_ideal_affine_small k K c,
    actual_original_plane_fixed_ideal_affine_cut k K c hSupport,
    actual_original_plane_fixed_ideal_affine_stable k K c⟩

theorem actual_original_plane_fixed_ideal_homogeneous_profile
    (k : Type u) [Field k] (K : (Proj (planeGrading k)).IdealSheafData)
    (c : k) (hSupport : (K.support : Set (Proj (planeGrading k))) ⊆
      Proj.basicOpen (planeGrading k) (originalPlaneLinearInfinityForm k c).val) :
    EPI.Endpoint.Profile (fun d : ℕ => match d with
      | 0 => 0
      | d+1 => Module.finrank k (originalPlaneFixedIdealForms k K d)) := by
  let F := originalPlaneFixedIdealAffineForms k K c
  let _ : ∀ d, Module.Finite k (F d) := fun d => by
    cases d with
    | zero =>
      change Module.Finite k (⊥ : Submodule k (MvPolynomial (Fin 2) k))
      infer_instance
    | succ d =>
      change Module.Finite k ((originalPlaneFixedIdealForms k K d).map
        (originalPlaneFixedIdealDehom k c d))
      infer_instance
  have h := (actual_original_plane_fixed_ideal_affine_filtered k K c hSupport).profile
  have hEq : (fun d : ℕ => Module.finrank k (F d)) = (fun d : ℕ => match d with
    | 0 => 0
    | d+1 => Module.finrank k (originalPlaneFixedIdealForms k K d)) := by
    funext d
    cases d with
    | zero =>
      change Module.finrank k (⊥ : Submodule k (MvPolynomial (Fin 2) k)) = 0
      exact finrank_bot k (MvPolynomial (Fin 2) k)
    | succ d =>
      exact (originalPlaneFixedIdealAffineEquiv k K c d).finrank_eq.symm
  rw [←hEq]
  exact h

end
end BiranII.OriginalPlaneFixedIdealHomogeneous
