import EPIAlphaOriginalSecondAffineCenter

/-! An actual regular parameter/center pair at every point of the
original old fibre of the simultaneous first family. The original
Cartier centre is derived from the actual slow central divisor. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.RadialChart
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : Cover Y s} {W : Ten → Fin 2 → PowerSeries K}
variable [CharZero K] [IsAlgClosed K]
variable {t : central e ⟶ Surface W}

theorem alpha_actual_second_regular_pair_every_old_point
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    [Flat (family W)] (x : central e) :
    ∃ U : (Surface W).affineOpens, t x ∈ U.val ∧
      ∃ g : Γ(Surface W,U.val),
        (alphaActualSecondCenter V t).ideal U = Ideal.span
          (insert (alphaActualTau W U) (Set.singleton g)) ∧
        IsRegular (alphaActualTau W U) ∧
        ∀ y : Γ(Surface W,U.val),
          g*y ∈ Ideal.span (Set.singleton (alphaActualTau W U)) →
            y ∈ Ideal.span (Set.singleton (alphaActualTau W U)) := by
  let X := Surface W
  let Old := central e
  let D := FiberEquation.center V
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  obtain ⟨W₀,hxW,c,hc,hD⟩ := alpha_actual_center_effectiveCartier a h x
  obtain ⟨Q,hQ,hQW⟩ := t.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp W₀.val.isOpen
  let O : X.Opens := ⟨Q,hQ⟩
  have hxO : t x ∈ O := by
    change x ∈ t ⁻¹' Q
    rw [hQW]
    exact hxW
  obtain ⟨U₀,hUa,hxU₀,hUO⟩ := exists_isAffineOpen_mem_and_subset hxO
  let U : X.affineOpens := ⟨U₀,hUa⟩
  let Uold := alphaActualOldOpen h U
  have hUW : Uold.val ≤ W₀.val := by
    intro z hz
    have hz' : t z ∈ Q := hUO (show t z ∈ U₀ from hz)
    have hzQ : z ∈ t ⁻¹' Q := hz'
    change z ∈ (W₀.val : Set Old)
    rw [← hQW]
    exact hzQ
  let ρ : Γ(Old,W₀.val) ⟶ Γ(Old,Uold.val) :=
    Old.presheaf.map (homOfLE hUW).op
  let b := ρ c
  have hb : IsSMulRegular Γ(Old,Uold.val) b :=
    W₀.property.isSMulRegular_map hUW hc
  have hD' : D.ideal Uold = Ideal.span (Set.singleton b) :=
    D.ideal_eq_span_singleton_of_le hUW hD
  let F := alphaActualReduction h U
  let τ := alphaActualTau W U
  let J := (alphaActualSecondCenter V t).ideal U
  have hF : Function.Surjective F := alpha_actual_affine_reduction_surjective h U
  have hk : RingHom.ker F = Ideal.span (Set.singleton τ) :=
    alpha_actual_affine_reduction_kernel h U
  obtain ⟨g,hg⟩ := hF b
  have hgspan : (Ideal.span (Set.singleton g)).map F = Ideal.span (Set.singleton b) :=
    (Ideal.map_span F (Set.singleton g)).trans
      ((congrArg Ideal.span (Set.image_singleton (f := ⇑F) (a := g))).trans
        (congrArg (fun d => Ideal.span (Set.singleton d)) hg))
  have hJ : J = (Ideal.span (Set.singleton b)).comap F :=
    (alpha_actual_affine_center_comap (V := V) h U).trans (congrArg (Ideal.comap F) hD')
  have hPair : J = Ideal.span (insert τ (Set.singleton g)) := by
    calc
      J = ((Ideal.span (Set.singleton g)).map F).comap F :=
        hJ.trans (congrArg (Ideal.comap F) hgspan.symm)
      _ = Ideal.span (Set.singleton g) ⊔ RingHom.ker F :=
        Ideal.comap_map_of_surjective F hF _
      _ = Ideal.span (Set.singleton τ) ⊔ Ideal.span (Set.singleton g) := by
        rw [hk,sup_comm]
      _ = _ := (Ideal.span_insert τ (Set.singleton g)).symm
  refine ⟨U,hxU₀,g,hPair,alpha_actual_flat_parameter_regular U,?_⟩
  intro y hy
  have hz : F (g*y) = 0 := RingHom.mem_ker.mp (hk.symm ▸ hy)
  have hy₀ : F y = 0 := by
    apply hb
    change b * F y = b * 0
    rw [← hg, ← map_mul, hz, mul_zero]
  exact hk ▸ (RingHom.mem_ker.mpr hy₀)

end
end EPI.Incidence.Coble.ActualSecondGeometry
