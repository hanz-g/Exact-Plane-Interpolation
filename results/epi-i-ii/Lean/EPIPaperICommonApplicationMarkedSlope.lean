import EPIPaperICommonApplicationRadialFractions

/-! Recover the slope after inverting a nonzero displacement factor -/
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
variable (d : BranchFactor v φ ε D p y)
variable {W : Ten → Fin 2 → K} {j : Ten}
include d in
theorem BranchFactor.plane_chart (α : S →+* A) (e : A →+* K) (l : e.comp α = ε)
    (u : IsUnit (α D)) (n : IsUnit (α (y i))) :
    ∃ ρ : B →+* A, ρ.comp (radial v i) = α.comp φ.toRingHom ∧
      e.comp ρ = MvPolynomial.eval ![0, ε (y i.rev) / ε (y i)] := by
  let z := (↑(n.unit⁻¹) : A) * α (y i.rev)
  have h : α (y i) * z = α (y i.rev) := by
    dsimp only [z]
    rw [← mul_assoc,n.unit.mul_inv_of_eq n.unit_spec,one_mul]
  refine ⟨branchChart α z v φ i,branchChart_plane α z (d.ratio α u h),?_⟩
  rw [branchChart_endpoint α z e l d]
  have t (a : S) : e (α a) = ε a := RingHom.congr_fun l a
  have nz : ε (y i) ≠ 0 := by rw [← t]; exact (n.map e).ne_zero
  have a := congrArg e h
  rw [map_mul,t,t,mul_comm] at a
  rw [(eq_div_iff nz).mpr a]

def chartDen (φ : B →ₐ[K] S) (D : S) (y : Fin 2 → S) (i : Fin 2)
    (L : ProjectiveMarks.Window W j) : S :=
  D * y i * φ L.mask

end
end EPI.Incidence.Coble.TwoWeights.Applications
