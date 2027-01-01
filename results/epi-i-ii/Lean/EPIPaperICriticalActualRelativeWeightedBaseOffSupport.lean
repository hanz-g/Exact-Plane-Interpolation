import EPIPaperICriticalActualRelativeReesOffCenterArm
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! On the actual original relative plane, every weighted mark product
is supported inside the union of the physical centres. This only removes
the off-centre obstruction; it does not identify a Cartier generator on
a marked branch or use any projective line-bundle hypothesis. -/
namespace EPIPaperI.CriticalActualRelativeWeightedBaseOffSupport
open AlgebraicGeometry CategoryTheory TopologicalSpace
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesOffCenterArm
open scoped AlgebraicGeometry BigOperators

noncomputable section
universe u
variable {k : Type u} [Field k]

private theorem weighted_product_not_le_of_center_not_le
    (p : Marks k) (n : Fin 10 → ℕ) (x : PrimeSpectrum (Plane k))
    (hx : ¬ center p ≤ x.asIdeal) (s : Finset (Fin 10)) :
    ¬ (∏ i ∈ s, mark p i ^ n i) ≤ x.asIdeal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top, top_le_iff]
    exact x.isPrime.ne_top
  | insert i s hi hs =>
    rw [Finset.prod_insert hi]
    intro h
    rcases x.isPrime.mul_le.mp h with h' | h'
    · by_cases hn : n i = 0
      · rw [hn, pow_zero, Ideal.one_eq_top, top_le_iff] at h'
        exact x.isPrime.ne_top h'
      · have hz : x ∈ PrimeSpectrum.zeroLocus ((mark p i ^ n i : Ideal (Plane k)) : Set (Plane k)) :=
          h'
        rw [PrimeSpectrum.zeroLocus_pow (mark p i) hn] at hz
        have hm : mark p i ≤ x.asIdeal := hz
        exact hx (le_trans (show center p ≤ mark p i from iInf_le (mark p) i) hm)
    · exact hs h'

theorem original_relative_weighted_base_support_avoids_off_center
    (p : Marks k) (n : Fin 10 → ℕ) :
    relativeCenterComplement p ≤ (Scheme.IdealSheafData.ofIdealTop
      ((∏ i : Fin 10, mark p i ^ n i).map
        (Scheme.ΓSpecIso (CommRingCat.of (Plane k))).inv.hom)).support.compl := by
  let R := CommRingCat.of (Plane k)
  let X := Spec R
  let W : X.Opens := relativeCenterComplement p
  let e := (Scheme.ΓSpecIso R).inv
  let K : Ideal R := ∏ i : Fin 10, mark p i ^ n i
  let J : X.IdealSheafData := Scheme.IdealSheafData.ofIdealTop (K.map e.hom)
  have hc : (K.map e.hom).comap e.hom = K :=
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso e)
  have hs : (J.support : Set X) = PrimeSpectrum.zeroLocus (K : Set R) := by
    change X.zeroLocus (U := ⊤) (K.map e.hom) = PrimeSpectrum.zeroLocus (K : Set R)
    exact (AlgebraicGeometry.Spec_zeroLocus (R := R) (K.map e.hom : Set Γ(X, ⊤))).trans
      (congrArg PrimeSpectrum.zeroLocus (congrArg (fun I : Ideal R => (I : Set R)) hc))
  change W ≤ J.support.compl
  intro x hx
  change x ∉ (J.support : Set X)
  intro h
  have hz : x ∈ PrimeSpectrum.zeroLocus (K : Set R) := hs ▸ h
  have hK : (∏ i : Fin 10, mark p i ^ n i) ≤ x.asIdeal := hz
  exact weighted_product_not_le_of_center_not_le p n x
    ((relative_center_complement_membership p x).mp hx) Finset.univ hK

end
end EPIPaperI.CriticalActualRelativeWeightedBaseOffSupport
