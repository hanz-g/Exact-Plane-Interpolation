import EPIPaperICommonApplicationPlaneBranchFactor

/-! A single slope relation gives the exact ring map of the chosen radial chart -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open scoped AlgebraicGeometry Matrix
universe u
variable {K S A : Type u} [Field K] [CommRing S] [Algebra K S] [CommRing A]
variable {v : Fin 2 → K} {φ : Polys K →ₐ[K] S} {ε : S →+* K}
    {D p : S} {y : Fin 2 → S} {i : Fin 2}
local notation "B" => Polys K
variable (α : S →+* A) (z : A)
def branchChart (v : Fin 2 → K) (φ : Polys K →ₐ[K] S) (i : Fin 2) : B →+* A :=
  MvPolynomial.eval₂Hom (α.comp (algebraMap K S)) ![α (φ (delta v i)),z]

theorem branchChart_plane
    (r : α (φ (delta v i)) * z = α (φ (delta v i.rev))) :
    (branchChart α z v φ i).comp (radial v i) = α.comp φ.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro k
    change branchChart α z v φ i (radial v i (C k)) = α (φ (algebraMap K B k))
    rw [radial_C,branchChart,eval₂Hom_C,AlgHom.commutes]
    rfl
  intro k
  change branchChart α z v φ i (radial v i (X k)) = α (φ (X k))
  rw [radial_X]
  have c (j : Fin 2) : α (φ (delta v j)) + α (algebraMap K S (v j)) = α (φ (X j)) := by
    rw [delta,map_sub,map_sub,show φ (C (v j)) = algebraMap K S (v j) from φ.commutes _,
      sub_add_cancel]
  have t : k = i ∨ k = i.rev := by fin_cases k <;> fin_cases i <;> decide
  rcases t with rfl|rfl
  · rw [ray_eq,map_add,map_mul,map_one,mul_one,branchChart,eval₂Hom_X',eval₂Hom_C]
    exact c _
  rw [ray_rev,map_add,map_mul,branchChart,eval₂Hom_X',eval₂Hom_X',eval₂Hom_C]
  change α (φ (delta v i)) * z + α (algebraMap K S (v i.rev)) = _
  rw [r,c]

theorem branchChart_endpoint (e : A →+* K) (l : e.comp α = ε)
    (d : BranchFactor v φ ε D p y) :
    e.comp (branchChart α z v φ i) = MvPolynomial.eval ![0,e z] := by
  have t (a : S) : e (α a) = ε a := RingHom.congr_fun l a
  apply MvPolynomial.ringHom_ext
  · intro k
    rw [RingHom.comp_apply,branchChart,eval₂Hom_C,RingHom.comp_apply,t,d.scalar,eval_C]
  intro k
  rw [RingHom.comp_apply,branchChart,eval₂Hom_X',eval_X]
  have u : ε (φ (delta v i)) = 0 := by
    rw [show ε (φ (delta v i)) = MvPolynomial.eval v (delta v i) from
      RingHom.congr_fun d.point _,delta,map_sub,eval_X,eval_C,sub_self]
  rcases (show k = 0 ∨ k = 1 by fin_cases k <;> decide) with rfl|rfl
  · exact (t _).trans u
  rfl

end
end EPI.Incidence.Coble.TwoWeights.Applications
