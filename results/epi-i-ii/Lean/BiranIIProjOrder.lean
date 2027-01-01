import BiranIITauOrder
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! The chart test on the degree-zero homogeneous localization of the Rees
algebra. All natural orders are allowed; coefficient maps are the canonical
structure maps, and no choices of fraction field are required here. -/
namespace BiranII
noncomputable section
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

theorem contract_chart_power (I : Ideal A) (n : ℕ) (e : B ≃ₐ[A] C) :
    Ideal.comap (algebraMap A B) (I.map (algebraMap A B) ^ n) =
      Ideal.comap (algebraMap A C) (I.map (algebraMap A C) ^ n) := by
  let g : B →+* C := e.toAlgHom.toRingHom
  have h : g.comp (algebraMap A B) = algebraMap A C := RingHom.ext (fun a => e.commutes a)
  have hg : Function.Bijective g := e.bijective
  rw [← h, ← Ideal.map_map, ← Ideal.map_pow g (I.map (algebraMap A B)) n,
    ← Ideal.comap_comap,
    Ideal.comap_map_of_bijective g hg]

def projOrderIdeal (I : Ideal A) (n : ℕ) : Ideal A :=
  ⨅ (f : A) (hf : f ∈ I),
    let Bf := HomogeneousLocalization.Away (reesAlgebra.grade I)
      (reesAlgebra.monomialDegreeOne hf)
    Ideal.comap (algebraMap A Bf) (I.map (algebraMap A Bf) ^ n)

theorem proj_order_eq_tau (I : Ideal A) (n : ℕ) :
    projOrderIdeal I n = tauOrderIdeal I n := by
  unfold projOrderIdeal tauOrderIdeal
  apply iInf_congr
  intro f
  apply iInf_congr
  intro hf
  exact contract_chart_power I n (reesAlgebra.awayEquivAffineBlowup (Localization.Away f) hf)

end
end BiranII
