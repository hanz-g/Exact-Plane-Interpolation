import BiranIIProjectiveLabelledHyperplaneAway
import BiranIIProjectiveCoordinateChartBasis

/-! On a surviving projective chart the exact hyperplane map has the
literal principal kernel consisting of the one deleted ratio. -/
namespace BiranII.ProjectiveLabelledHyperplaneAwayKernel
open MvPolynomial HomogeneousLocalization
open BiranII.PolynomialDeletePivot BiranII.ProjectiveCoordinateChartBasis
open BiranII.ProjectiveLabelledHyperplaneAway
set_option autoImplicit false
noncomputable section
universe u v

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {k : Type (max u v)} [CommRing k] (a : σ) (b : {j : σ // j ≠ a})
local notation "σa" => ({j : σ // j ≠ a})
local notation "σb" => ({j : σ // j ≠ b.val})
local notation "GP" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "GD" => (MvPolynomial.homogeneousSubmodule σa k)
local notation "HP" => (Away GP (MvPolynomial.X b.val))
local notation "HD" => (Away GD (MvPolynomial.X b))

private def removedLabel : σb := ⟨a, Ne.symm b.property⟩

private def survivingLabelsEquiv :
    {j : σb // j ≠ removedLabel a b} ≃ {j : σa // j ≠ b} where
  toFun j := ⟨⟨j.val.val, fun h => j.property (Subtype.ext h)⟩,
    fun h => j.val.property (congrArg Subtype.val h)⟩
  invFun j := ⟨⟨j.val.val, fun h => j.property (Subtype.ext h)⟩,
    fun h => j.val.property (congrArg Subtype.val h)⟩
  left_inv _j := Subtype.ext (Subtype.ext rfl)
  right_inv _j := Subtype.ext (Subtype.ext rfl)

private theorem normalised_hyperplane_away_composite :
    let w := removedLabel a b
    let eP : MvPolynomial σb k ≃ₐ[k] HP := projectiveCoordinateChartBasis b.val
    let eN : MvPolynomial {j : σb // j ≠ w} k ≃ₐ[k] MvPolynomial {j : σa // j ≠ b} k :=
      MvPolynomial.renameEquiv k (survivingLabelsEquiv a b)
    let eD : MvPolynomial {j : σa // j ≠ b} k ≃ₐ[k] HD := projectiveCoordinateChartBasis b
    let e := eN.trans eD
    let δ : MvPolynomial σb k →ₐ[k] MvPolynomial {j : σb // j ≠ w} k := polynomialDeletePivot w
    let ψ := projectiveLabelledHyperplaneAway (k := k) a b
    ψ.comp eP.toRingHom = e.toRingHom.comp δ.toRingHom := by
  classical
  intro w eP eN eD e δ ψ
  apply MvPolynomial.ringHom_ext
  · intro r
    change ψ (eP (MvPolynomial.C r)) = e (δ (MvPolynomial.C r))
    have hp : eP (MvPolynomial.C r) = algebraMap k HP r := eP.commutes r
    have hd : δ (MvPolynomial.C r) = MvPolynomial.C r := δ.commutes r
    have he : e (MvPolynomial.C r) = algebraMap k HD r := e.commutes r
    rw [hp, hd, he]
    exact projective_labelled_hyperplane_away_scalar a b r
  · intro j
    change ψ (eP (MvPolynomial.X j)) = e (δ (MvPolynomial.X j))
    have hp : eP (MvPolynomial.X j) = TauCeti.MvPolynomial.awayXRatio b.val j.val :=
      actual_projective_coordinate_chart_basis_variable b.val j
    rw [hp]
    by_cases h : j = w
    · subst j
      have hd : δ (MvPolynomial.X w) = 0 := by
        change polynomialDeletePivot (k := k) w (MvPolynomial.X w) = 0
        simp [polynomialDeletePivot]
      rw [hd, map_zero]
      exact projective_labelled_hyperplane_away_ratio_zero a b
    · let j' := survivingLabelsEquiv a b ⟨j, h⟩
      have hd : δ (MvPolynomial.X j) = MvPolynomial.X (⟨j, h⟩ : {j : σb // j ≠ w}) :=
        polynomialDeletePivot_X w ⟨j, h⟩
      have he : e (MvPolynomial.X (⟨j, h⟩ : {j : σb // j ≠ w})) =
          TauCeti.MvPolynomial.awayXRatio (R := k) b j'.val := by
        change eD (MvPolynomial.rename (survivingLabelsEquiv a b)
          (MvPolynomial.X (⟨j, h⟩ : {j : σb // j ≠ w}))) = _
        rw [MvPolynomial.rename_X]
        exact actual_projective_coordinate_chart_basis_variable b j'
      rw [hd, he]
      exact projective_labelled_hyperplane_away_ratio_keep a b j'.val

theorem projective_labelled_hyperplane_away_kernel :
    let ψ := projectiveLabelledHyperplaneAway (k := k) a b
    Function.Surjective ψ ∧ RingHom.ker ψ =
      Ideal.span ({TauCeti.MvPolynomial.awayXRatio (R := k) b.val a} : Set HP) := by
  intro ψ
  let w := removedLabel a b
  let eP : MvPolynomial σb k ≃ₐ[k] HP := projectiveCoordinateChartBasis b.val
  let eN : MvPolynomial {j : σb // j ≠ w} k ≃ₐ[k] MvPolynomial {j : σa // j ≠ b} k :=
    MvPolynomial.renameEquiv k (survivingLabelsEquiv a b)
  let eD : MvPolynomial {j : σa // j ≠ b} k ≃ₐ[k] HD := projectiveCoordinateChartBasis b
  let e := eN.trans eD
  let δ : MvPolynomial σb k →ₐ[k] MvPolynomial {j : σb // j ≠ w} k := polynomialDeletePivot w
  have hc : ψ.comp eP.toRingHom = e.toRingHom.comp δ.toRingHom :=
    normalised_hyperplane_away_composite (k := k) a b
  have hs : Function.Surjective (ψ.comp eP.toRingHom) := hc.symm ▸
    (e.surjective.comp (polynomialDeletePivot_surjective (k := k) w))
  refine ⟨fun z => by obtain ⟨y, hy⟩ := hs z; exact ⟨eP y, hy⟩, ?_⟩
  have h0 : (RingHom.ker ψ).comap eP.toRingHom =
      Ideal.span ({MvPolynomial.X w} : Set (MvPolynomial σb k)) := by
    rw [RingHom.comap_ker, hc, RingHom.ker_comp_of_injective _ e.injective]
    exact polynomialDeletePivot_ker (k := k) w
  have h1 := congrArg (Ideal.map eP.toRingHom) h0
  rw [Ideal.map_comap_of_surjective eP.toRingHom eP.surjective,
    Ideal.map_span, Set.image_singleton] at h1
  exact h1.trans (congrArg (fun z : HP => Ideal.span ({z} : Set HP))
    (actual_projective_coordinate_chart_basis_variable b.val w))

end
end BiranII.ProjectiveLabelledHyperplaneAwayKernel
