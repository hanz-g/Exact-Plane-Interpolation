import EPI.TorsionMarks

/-! Every prescribed special member of a full system has a compatible generic member. Restrictions lift without choosing a section of the quotient map. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open EPIShared.ActualAtSitesMatrix BiranII

theorem packed_coeff {d : ℕ} {c : Lower K d} {b : Lower L d}
    (h : ∀ i, Related p (packSource K d c i) (packSource L d b i)) :
    Coeff p (polynomial K d c) (polynomial L d b) := by
  simp only [polynomial,LinearMap.coe_mk,AddHom.coe_mk]
  apply (polynomialLink p).toLink.sum
  intro i _
  apply (polynomialLink p).toLink.sum
  intro j _
  exact Coeff.monomial' _ _ (h ⟨i,j⟩)

theorem MarkedPair.kernel (t : MarkedPair p v w) {n : Ten → ℕ} {d : ℕ}
    (l : Function.Surjective (atSites n v d)) {c : Lower K d} (h : atSites n v d c = 0) :
    ∃ b, atSites n w d b = 0 ∧ Coeff p (polynomial K d c) (polynomial L d b) := by
  have k := jet_apply n v d c
  rw [h,map_zero] at k
  obtain ⟨y,m,q⟩ := (t.entries n d).lift_kernel (jet_full l) k
  obtain ⟨b,rfl⟩ := (packSource L d).surjective y
  rw [jet_apply,map_eq_zero_iff _ (packTarget L n).injective] at m
  exact ⟨b,m,packed_coeff q⟩

theorem MarkedPair.sectionLift (t : MarkedPair p v w) (l : Full v a)
    (h : f ∈ sections v a) : ∃ g ∈ sections w a, Coeff p f g := by
  obtain ⟨j,k⟩ := mem_sections.mp h
  have e : f ∈ LinearMap.range (polynomial K (a.1.toNat+1)) := by
    rwa [polynomial_range,mem_restrictTotalDegree]
  obtain ⟨c,rfl⟩ := e
  obtain ⟨b,m,q⟩ := t.kernel l ((atSites_iff_ideal c _ v).mpr k)
  exact ⟨_,mem_sections.mpr ⟨polynomial_degree b,(atSites_iff_ideal b _ w).mp m⟩,q⟩

theorem MarkedPair.restrictLift (t : MarkedPair p v w) (l : Full v a) (f : R K) (g : R L) :
    (quotientLink p f g).toLink.Lifts (W v f a) (W w g a) := by
  intro x h
  obtain ⟨r,e,rfl⟩ := mem_W.mp h
  obtain ⟨s,m,q⟩ := t.sectionLift l e
  exact ⟨_,mem_W.mpr ⟨s,m,rfl⟩,r,s,q,rfl,rfl⟩

end
end EPI.Incidence.Coble.Torsion
