import EPI.CuspCertified

/-! Use the actual nine unordered pairs and both endpoint coefficients of the marked sextic. The quotient constant and all nodes are obtained from the same Hensel solution. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

def pairs (x : Point R) :=
  ∏ i : Fin 9, contact x (node i).1 * contact x (node i).2

def factor (x : Point R) := 2 * (pairs x)^3

theorem factor_map (f : R →+* S) (x : Point R) : f (factor x) = factor (f ∘ x) := by
  simp only [factor,pairs,contact,map_mul,map_pow,map_prod,map_ofNat,Function.comp_apply]

def testMatrix (v : Ten → R × R) (x : Point R) := block v (x 0) (x 4) (factor x)

theorem test_map {v : Ten → R × R} {w : Ten → S × S} {f : R →+* S}
    (h : sends f v w) (x : Point R) :
    (testMatrix v x).map f = testMatrix w (f ∘ x) := by
  rw [testMatrix,testMatrix,block_map h,factor_map]
  rfl

theorem det_map {v : Ten → R × R} {w : Ten → S × S} {f : R →+* S}
    (h : sends f v w) (x : Point R) :
    f (testMatrix v x).det = (testMatrix w (f ∘ x)).det := by
  rw [RingHom.map_det,RingHom.mapMatrix_apply,test_map h]

set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
theorem residues :
    let x := seed (ZMod (13^2))
    x 0 = 7 ∧ x 4 = 4 ∧ pairs x = 5 ∧ factor x = 81 := by
  simp only [factor,pairs,Fin.prod_univ_succ]
  decide +kernel

theorem exact_sample : ExactTwo (testMatrix integralSite solution).det := by
  apply exact_two
  rw [test_map mod169,precision,testMatrix,residues.1,residues.2.1,residues.2.2.2]
  rfl

theorem nonzero (e : FieldOfDefinition →+* K) :
    (testMatrix (site (point e)) (point e)).det ≠ 0 := by
  have h := det_map (sites_map modelPoint loc) modelPoint
  rw [loc_model] at h
  exact reduced_ne (RingHom.id O) e rfl ((det_map sites_real solution).trans h.symm)
    (det_map (sites_map modelPoint e) modelPoint) exact_sample.nonzero

end
end EPI.Incidence.Coble.Cusp
