import EPI.SeamProductEvaluate

/-! Lagrange sections on an arbitrary base ring exist because the pairwise differences are units. -/
namespace EPI.Incidence.Coble.BridgeProduct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.ProjectiveRows
open Polynomial Bridge
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K] {e : FieldOfDefinition →+* K}
variable {ι : Type*} [Fintype ι] {f : ι → A} {i j : ι} {σ : A →+* B}

theorem delta (d : Distinct f) (i : ι) :
    ∃ L : Polynomial A, L.eval (f i) = 1 ∧ ∀ j, j ≠ i → L.eval (f j) = 0 := by
  classical
  let v := nodes f (univ.erase i)
  have u : IsUnit (v.eval (f i)) := by
    simp only [v,nodes,eval_prod,eval_sub,eval_X,eval_C]
    exact IsUnit.prod_iff.mpr fun j h => d i j (mem_erase.mp h).1.symm
  obtain ⟨a,r⟩ := isUnit_iff_exists_inv.mp u
  refine ⟨v * C a,by rw [eval_mul,eval_C,r],fun j n => ?_⟩
  have h : X - C (f j) ∣ v := dvd_prod_of_mem (fun j => X - C (f j))
    (mem_erase.mpr ⟨n,mem_univ _⟩)
  have x : v.eval (f j) = 0 := dvd_iff_isRoot.mp h
  rw [eval_mul,x,zero_mul]

theorem interpolate (d : Distinct f) (v : ι → A) : ∃ P : Polynomial A, values f P = v := by
  classical
  choose L h z using delta d
  refine ⟨∑ i, C (v i)*L i,?_⟩
  funext i
  rw [values_apply,eval_finsetSum,sum_eq_single i]
  · rw [eval_mul,eval_C,h,mul_one]
  · intro j _ t
    rw [eval_mul,z j i t.symm,mul_zero]
  exact fun r => (r (mem_univ _)).elim
end
end EPI.Incidence.Coble.BridgeProduct
