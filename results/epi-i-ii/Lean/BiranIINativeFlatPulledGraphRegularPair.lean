import BiranIISecondPhysicalGraphPivotRegular
import BiranIINativeFlatRegularPair
import BiranIINativeGraphDistinctVariableRegular
import Mathlib.RingTheory.RingHom.Flat

/-! The actual two original translated graph generators stay a regular
pair under the genuine flat generic chart coefficient extension.
No zero-parameter quotient and no chosen abstract substitute. -/
namespace BiranII.NativeFlatPulledGraphRegularPair
open BiranII.OriginalTauRatioGraphPowers BiranII.NativeFlatRegularPair
open BiranII.NativeGraphDistinctVariableRegular
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u
private theorem nz_of_regular {T : Type u} [CommRing T] {a : T}
    (h : IsLeftRegular a) : a ∈ T⁰ := by
  apply isRegular_iff_mem_nonZeroDivisors.mp
  exact ⟨h,fun x y hxy => h (by simpa only [mul_comm] using hxy)⟩

theorem actual_flat_pulled_graph_regular_pair
    {C B S : Type u} [CommRing C] [CommRing B] [CommRing S]
    (φ : MvPolynomial (Fin 2) C →+* B) (hφ : φ.Flat)
    (ψ : B →+* S) (hψ : ψ.Flat) (q : Fin 2 → C) (J : Ideal B)
    (hJ : J = (RingHom.ker (MvPolynomial.eval q)).map φ) :
    let x (i : Fin 2) := ψ (φ (MvPolynomial.X i - MvPolynomial.C (q i)))
    Ideal.span (Set.range x) = J.map ψ ∧
    Ideal.span ({x 0,x 1} : Set S) = J.map ψ ∧
    x 0 ∈ S⁰ ∧ x 1 ∈ S⁰ ∧
    Ideal.Quotient.mk (Ideal.span ({x 0} : Set S)) (x 1) ∈
      (S ⧸ Ideal.span ({x 0} : Set S))⁰ := by
  classical
  intro x
  let P := MvPolynomial (Fin 2) C
  let e : P ≃+* P := ratioOriginToGraph C q
  let F : P →+* S := ψ.comp (φ.comp e.toRingHom)
  have hE : e.toRingHom.Flat := RingHom.Flat.of_bijective e.bijective
  have hF : F.Flat := (hE.comp hφ).comp hψ
  let _ : Algebra P S := F.toAlgebra
  let _ : Module.Flat P S := RingHom.flat_algebraMap_iff.mp hF
  have hx (i : Fin 2) : algebraMap P S (MvPolynomial.X i) = x i := by
    change ψ (φ (e (MvPolynomial.X i))) = x i
    rw [show e (MvPolynomial.X i) = MvPolynomial.X i - MvPolynomial.C (q i)
      from ratio_origin_to_graph_X C q i]
  have h0 : (MvPolynomial.X (0 : Fin 2) : P) ∈ P⁰ := nz_of_regular MvPolynomial.isRegular_X.left
  have h1 : (MvPolynomial.X (1 : Fin 2) : P) ∈ P⁰ := nz_of_regular MvPolynomial.isRegular_X.left
  have h01 : Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X (0 : Fin 2)} : Set P))
      (MvPolynomial.X (1 : Fin 2)) ∈ (P ⧸ Ideal.span ({MvPolynomial.X (0 : Fin 2)} : Set P))⁰ :=
    nz_of_regular (actual_distinct_variable_quotient_regular (R := C) (by decide : (0 : Fin 2) ≠ 1))
  obtain ⟨hA,hB,hAB⟩ := actual_native_flat_mapped_regular_pair (B := S)
    (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)) h0 h1 h01
  change algebraMap P S (MvPolynomial.X (0 : Fin 2)) ∈ S⁰ at hA
  change algebraMap P S (MvPolynomial.X (1 : Fin 2)) ∈ S⁰ at hB
  change Ideal.Quotient.mk (Ideal.span ({algebraMap P S (MvPolynomial.X (0 : Fin 2))} : Set S))
    (algebraMap P S (MvPolynomial.X (1 : Fin 2))) ∈
      (S ⧸ Ideal.span ({algebraMap P S (MvPolynomial.X (0 : Fin 2))} : Set S))⁰ at hAB
  rw [hx 0] at hA
  rw [hx 1] at hB
  rw [hx 0,hx 1] at hAB
  let s (i : Fin 2) : P := MvPolynomial.X i - MvPolynomial.C (q i)
  have hSpan : J.map ψ = Ideal.span (Set.range x) := by
    have hJspan : J = (Ideal.span (Set.range s)).map φ :=
      hJ.trans (congrArg (Ideal.map φ) (ratio_graph_eval_kernel C q))
    calc
      J.map ψ = ((Ideal.span (Set.range s)).map φ).map ψ := congrArg (Ideal.map ψ) hJspan
      _ = (Ideal.span (Set.range s)).map (ψ.comp φ) := Ideal.map_map φ ψ
      _ = Ideal.span ((ψ.comp φ) '' Set.range s) := Ideal.map_span _ _
      _ = Ideal.span (Set.range x) := congrArg Ideal.span (Set.range_comp' (ψ.comp φ) s).symm
  have hR : (Set.range x : Set S) = {x 0,x 1} := by
    ext z
    change (∃ i : Fin 2, x i = z) ↔ z ∈ ({x 0,x 1} : Set S)
    constructor
    · rintro ⟨i,rfl⟩
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hz
      rcases Set.mem_insert_iff.mp hz with h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  exact ⟨hSpan.symm,(congrArg Ideal.span hR).symm.trans hSpan.symm,hA,hB,hAB⟩

end
end BiranII.NativeFlatPulledGraphRegularPair
