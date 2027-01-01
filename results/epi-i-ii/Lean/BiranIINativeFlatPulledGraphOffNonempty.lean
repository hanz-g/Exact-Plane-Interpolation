import BiranIINativeFlatPulledAffineChart
import BiranIISecondPhysicalGraphPivotRegular
import Mathlib.RingTheory.Flat.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The genuine translated graph pivot of the original second center
survives the actual flat generic scalar change.  On a nonempty
pulled marked affine this gives a genuine nonzero ideal, hence a
point of the true off-center complement in the integral base.
The pivot is the selected graph's X₀-C(axis₀), not a substitute. -/
namespace BiranII.NativeFlatPulledGraphOffNonempty
open AlgebraicGeometry CategoryTheory TopologicalSpace
open BiranII.NativeFlatPulledAffineChart BiranII.SecondPhysicalGraphPivotRegular
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_flat_graph_pivot_nonzero {C B S : Type u}
    [CommRing C] [CommRing B] [CommRing S] [Nontrivial S]
    (φ : MvPolynomial (Fin 2) C →+* B) (hφ : φ.Flat)
    (ψ : B →+* S) (hψ : ψ.Flat) (axis : Fin 2 → C) (i : Fin 2) :
    ψ (φ (MvPolynomial.X i - MvPolynomial.C (axis i))) ≠ 0 := by
  let P := MvPolynomial (Fin 2) C
  let x : P := MvPolynomial.X i - MvPolynomial.C (axis i)
  let _ : Algebra P B := φ.toAlgebra
  let _ : Module.Flat P B := hφ
  have hReg : IsSMulRegular P x :=
    (second_original_translated_graph_pivot_regular C axis i).isSMulRegular
  have hB : IsSMulRegular B (φ x) := hReg.of_flat
  let _ : Algebra B S := ψ.toAlgebra
  let _ : Module.Flat B S := hψ
  have hS : IsSMulRegular S (ψ (φ x)) := hB.of_flat
  exact (isLeftRegular_iff.mpr hS).ne_zero

theorem actual_native_flat_pulled_graph_off_nonempty
    {T Y : Scheme.{u}} [IsIntegral T]
    (f : T ⟶ Y) (D : Y.IdealSheafData) (U : Y.affineOpens)
    (Q : FlatPulledAffineChart f U)
    (hV : (Q.V.val : Set ↥T).Nonempty)
    (C : Type u) [CommRing C] (axis : Fin 2 → C)
    (φ : MvPolynomial (Fin 2) C →+* Γ(Y,U.val))
    (hφ : φ.Flat)
    (hJ : D.ideal U = (RingHom.ker (MvPolynomial.eval axis)).map φ) :
    ((D.comap f).support.compl : Set ↥T).Nonempty := by
  let S : Type u := Γ(T,Q.V.val)
  obtain ⟨y,hy⟩ := hV
  let _ : IsDomain S := @IsIntegral.component_integral T _ Q.V.val ⟨⟨y,hy⟩⟩
  let ψ : Γ(Y,U.val) →+* S := Q.coeff.hom
  let x : MvPolynomial (Fin 2) C := MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (axis 0)
  have hx : x ∈ RingHom.ker (MvPolynomial.eval axis) := by
    change MvPolynomial.eval axis x = 0
    simp only [x,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_self]
  have hxJ : φ x ∈ D.ideal U :=
    hJ.symm ▸ Ideal.mem_map_of_mem φ hx
  have hMem : ψ (φ x) ∈ (D.ideal U).map ψ := Ideal.mem_map_of_mem ψ hxJ
  have hNe : ψ (φ x) ≠ 0 :=
    actual_flat_graph_pivot_nonzero φ hφ ψ Q.coeffFlat axis 0
  have hD : D.comap f ≠ ⊥ := by
    intro hbot
    have hI := actual_native_flat_pulled_affine_ideal f D U Q
    rw [hbot,Scheme.IdealSheafData.comap_bot] at hI
    have hZ := (Scheme.IdealSheafData.ofIdealTop_eq_bot_iff _).mp hI.symm
    let e := (Scheme.ΓSpecIso Γ(T,Q.V.val)).inv.hom
    have he : Function.Injective e :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(T,Q.V.val)).inv).1
    have hh : e (ψ (φ x)) ∈ ((D.ideal U).map ψ).map e := Ideal.mem_map_of_mem e hMem
    have hz : e (ψ (φ x)) = 0 := Ideal.mem_bot.mp (hZ ▸ hh)
    exact hNe (he (hz.trans (map_zero e).symm))
  by_contra hn
  have hSup : (D.comap f).support = ⊤ := by
    apply SetLike.ext
    intro x'
    constructor
    · intro _
      trivial
    · intro _
      by_contra hx'
      exact hn ⟨x',hx'⟩
  exact hD (Scheme.IdealSheafData.support_eq_top_iff.mp hSup)

end
end BiranII.NativeFlatPulledGraphOffNonempty
