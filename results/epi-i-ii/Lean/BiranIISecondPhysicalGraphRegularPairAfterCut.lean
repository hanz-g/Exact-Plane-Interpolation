import BiranIISecondPhysicalGraphQuotientCoeff
import BiranIINativeGraphDistinctVariableRegular

/-! The actual after-cut graph ideal of the selected original mark
has the two named literal cut axes as a regular pair. No flatness of
the parameter cut, and no assumption that its coefficient ring is a field. -/
namespace BiranII.SecondPhysicalGraphRegularPairAfterCut
open BiranII.SecondPhysicalGraphQuotientCoeff BiranII.OriginalTauRatioGraphPowers
open BiranII.OriginalTauFlatPowerTransfer BiranII.NativeGraphDistinctVariableRegular
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u

private theorem regular_to_nonzeroDivisors {S : Type u} [CommRing S] {g : S}
    (hg : IsLeftRegular g) : g ∈ S⁰ := by
  apply isRegular_iff_mem_nonZeroDivisors.mp
  refine ⟨hg,?_⟩
  intro x y hxy
  apply hg
  simpa only [mul_comm] using hxy

theorem actual_second_physical_graph_regular_pair_after_cut
    {C B : Type u} [CommRing C] [CommRing B] [Algebra (P C) B]
    [Module.Flat (P C) B] (L : Ideal C) (q : Fin 2 → C) (J : Ideal B)
    (hJ : J = (RingHom.ker (MvPolynomial.eval q)).map (algebraMap (P C) B)) :
    let f : B →+* chartCut B L := Ideal.Quotient.mk _
    let J₀ := J.map f
    let a (i : Fin 2) := cutTranslatedGraphCoeff B L q (MvPolynomial.X i)
    Ideal.span ({a 0,a 1} : Set (chartCut B L)) = J₀ ∧
      a 0 ∈ (chartCut B L)⁰ ∧ a 1 ∈ (chartCut B L)⁰ ∧
      Ideal.Quotient.mk (Ideal.span ({a 0} : Set (chartCut B L))) (a 1) ∈
        (chartCut B L ⧸ Ideal.span ({a 0} : Set (chartCut B L)))⁰ := by
  intro f J₀ a
  let D := C ⧸ L
  let B₀ := chartCut B L
  let e : P D →+* B₀ := cutTranslatedGraphCoeff B L q
  let _ : Algebra (P D) B₀ := e.toAlgebra
  let _ : Module.Flat (P D) B₀ := cut_translated_graph_coeff_flat B L q
  have hA (i : Fin 2) : a i = f (algebraMap (P C) B
      (MvPolynomial.X i - MvPolynomial.C (q i))) :=
    cut_translated_graph_coeff_axis B L q i
  have hR : (Set.range a : Set B₀) = {a 0,a 1} := by
    ext z
    change (∃ i : Fin 2, a i = z) ↔ z ∈ ({a 0,a 1} : Set B₀)
    constructor
    · rintro ⟨i,rfl⟩
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hz
      rcases Set.mem_insert_iff.mp hz with h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  have hJcut : J₀ = Ideal.span (Set.range a) := by
    let F : P C →+* B := algebraMap (P C) B
    let s (i : Fin 2) : P C := MvPolynomial.X i - MvPolynomial.C (q i)
    have hJspan : J = (Ideal.span (Set.range s)).map F :=
      hJ.trans (congrArg (Ideal.map F) (ratio_graph_eval_kernel C q))
    have haxes : (fun i : Fin 2 => (f.comp F) (s i)) = a :=
      funext fun i => (hA i).symm
    calc
      J₀ = ((Ideal.span (Set.range s)).map F).map f :=
        congrArg (Ideal.map f) hJspan
      _ = (Ideal.span (Set.range s)).map (f.comp F) := Ideal.map_map F f
      _ = Ideal.span ((f.comp F) '' Set.range s) := Ideal.map_span (f.comp F) _
      _ = Ideal.span (Set.range a) :=
        congrArg Ideal.span ((Set.range_comp' (f.comp F) s).symm.trans
          (congrArg Set.range haxes))
  have hReg (i : Fin 2) : IsLeftRegular (a i) := by
    have hu : IsSMulRegular (P D) (MvPolynomial.X i : P D) :=
      isLeftRegular_iff.mp MvPolynomial.isRegular_X.left
    exact (hu.of_flat (S := B₀)).isLeftRegular
  have hQ : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({a 0} : Set B₀)) (a 1)) := by
    let I : Ideal (P D) := Ideal.span ({MvPolynomial.X 0} : Set (P D))
    have hor : IsLeftRegular (Ideal.Quotient.mk I (MvPolynomial.X 1)) :=
      actual_distinct_variable_quotient_regular (by decide : (0 : Fin 2) ≠ 1)
    have hq := flat_extension_quotient_scalar_regular B₀ I (MvPolynomial.X 1) hor
    change IsLeftRegular (Ideal.Quotient.mk (I.map e) (a 1)) at hq
    have hi : I.map e = Ideal.span ({a 0} : Set B₀) := by
      change (Ideal.span ({MvPolynomial.X 0} : Set (P D))).map e = _
      calc
        _ = Ideal.span (e '' ({MvPolynomial.X 0} : Set (P D))) := Ideal.map_span e _
        _ = Ideal.span ({e (MvPolynomial.X 0)} : Set B₀) :=
          congrArg Ideal.span (Set.image_singleton (f := e) (a := (MvPolynomial.X 0 : P D)))
        _ = _ := rfl
    exact hi ▸ hq
  exact ⟨(congrArg Ideal.span hR).symm.trans hJcut.symm,
    regular_to_nonzeroDivisors (hReg 0),regular_to_nonzeroDivisors (hReg 1),
    regular_to_nonzeroDivisors hQ⟩

end
end BiranII.SecondPhysicalGraphRegularPairAfterCut
