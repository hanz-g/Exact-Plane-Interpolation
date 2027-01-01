import BiranIISecondPhysicalGraphRegularPairAfterCut

/-! The actual parameter ideal named in the original chart is the
extension of the coefficient cut. This lemma preserves the literal
translated graph generators in that very named quotient. -/
namespace BiranII.NativeGraphNamedCutRegularPair
open BiranII.SecondPhysicalGraphQuotientCoeff
open BiranII.SecondPhysicalGraphRegularPairAfterCut
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_graph_named_cut_regular_pair
    {C B : Type u} [CommRing C] [CommRing B] [Algebra (P C) B]
    [Module.Flat (P C) B] (L : Ideal C) (q : Fin 2 → C) (J : Ideal B)
    (hJ : J = (RingHom.ker (MvPolynomial.eval q)).map (algebraMap (P C) B))
    (K : Ideal B) (hK : (parameterIdeal L).map (algebraMap (P C) B) = K) :
    let f : B →+* (B ⧸ K) := Ideal.Quotient.mk K
    let a (i : Fin 2) := f (algebraMap (P C) B (MvPolynomial.X i - MvPolynomial.C (q i)))
    Ideal.span ({a 0,a 1} : Set (B ⧸ K)) = J.map f ∧
      a 0 ∈ (B ⧸ K)⁰ ∧ a 1 ∈ (B ⧸ K)⁰ ∧
      Ideal.Quotient.mk (Ideal.span ({a 0} : Set (B ⧸ K))) (a 1) ∈
        ((B ⧸ K) ⧸ Ideal.span ({a 0} : Set (B ⧸ K)))⁰ := by
  subst K
  intro f a
  let z (i : Fin 2) := cutTranslatedGraphCoeff B L q (MvPolynomial.X i)
  have hz (i : Fin 2) : z i = a i := cut_translated_graph_coeff_axis B L q i
  obtain ⟨hI,h0,h1,h01⟩ := actual_second_physical_graph_regular_pair_after_cut L q J hJ
  change Ideal.span ({z 0,z 1} : Set (chartCut B L)) = J.map f at hI
  change z 0 ∈ (chartCut B L)⁰ at h0
  change z 1 ∈ (chartCut B L)⁰ at h1
  change Ideal.Quotient.mk (Ideal.span ({z 0} : Set (chartCut B L))) (z 1) ∈
    ((chartCut B L) ⧸ Ideal.span ({z 0} : Set (chartCut B L)))⁰ at h01
  rw [hz 0,hz 1] at hI h01
  exact ⟨hI,hz 0 ▸ h0,hz 1 ▸ h1,h01⟩

end
end BiranII.NativeGraphNamedCutRegularPair
