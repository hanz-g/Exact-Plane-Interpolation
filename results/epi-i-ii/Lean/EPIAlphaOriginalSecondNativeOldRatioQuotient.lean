import EPIAlphaOriginalSecondNativeChartParameter
import Mathlib.Algebra.Polynomial.Inductions

/-! On the actual Alpha g-chart a quotient by the native τ/g is the
same old zero-fibre section ring, with the coefficient map preserved.
Use the universal property of the affine blowup and its actual
one-variable generation; no extra IsDomain assumption or surrogate. -/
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
variable {t : central e ⟶ Surface W}

open TauCeti.Localization
open scoped Polynomial

theorem alpha_actual_second_ratio_quotient_old
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens) (g : Γ(Surface W,U.val))
    (hp : (alphaActualSecondCenter V t).ideal U = Ideal.span
      (insert (alphaActualTau W U) (Set.singleton g)))
    (hr : ∀ x : Γ(Surface W,U.val), g*x ∈ Ideal.span (Set.singleton (alphaActualTau W U)) →
      x ∈ Ideal.span (Set.singleton (alphaActualTau W U))) :
    let A := Γ(Surface W,U.val)
    let J := (alphaActualSecondCenter V t).ideal U
    let B := AlphaSecondChartRing V t U g
    let τ := alphaActualTau W U
    let hτ : τ ∈ J := (congrArg (fun L => alphaActualTau W U ∈ L) hp).mpr (Ideal.subset_span (Set.mem_insert _ _))
    ∃ f : B →+* Γ(central e,(alphaActualOldOpen h U).val),
      Function.Surjective f ∧
      f.ker = Ideal.span (Set.singleton (alphaSecondRatio V t U g τ hτ)) ∧
      ∀ x : A, f (algebraMap A B x) = alphaActualReduction h U x := by
  let A := Γ(Surface W,U.val)
  let J := (alphaActualSecondCenter V t).ideal U
  let τ := alphaActualTau W U
  let B := AlphaSecondChartRing V t U g
  let S := Localization.Away g
  let O := Γ(central e,(alphaActualOldOpen h U).val)
  let F := alphaActualReduction h U
  let _ : Algebra A O := F.toAlgebra
  have hτ : τ ∈ J := (congrArg (fun L => alphaActualTau W U ∈ L) hp).mpr (Ideal.subset_span (Set.mem_insert _ _))
  let w := alphaSecondRatio V t U g τ hτ
  let ψ := algebraMap A B
  let M := Ideal.span (Set.singleton τ)
  have hF : Function.Surjective F := alpha_actual_affine_reduction_surjective h U
  have hk : RingHom.ker F = M := alpha_actual_affine_reduction_kernel h U
  have hτ₀ : F τ = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.mem_span_singleton_self τ)
  have hg : IsLeftRegular (algebraMap A O g) := by
    change IsLeftRegular (F g)
    intro x y hxy
    obtain ⟨x,rfl⟩ := hF x
    obtain ⟨y,rfl⟩ := hF y
    have h₀ : F (g*(x-y)) = 0 := by
      change F g * F x = F g * F y at hxy
      rw [map_mul,map_sub,mul_sub,hxy,sub_self]
    have hmem : g*(x-y) ∈ M := hk ▸ (RingHom.mem_ker.mpr h₀)
    have h₁ : x-y ∈ M := hr _ hmem
    have h₂ : F (x-y) = 0 := RingHom.mem_ker.mp (hk.symm ▸ h₁)
    exact sub_eq_zero.mp ((map_sub F x y).symm.trans h₂)
  have hI : J.map (algebraMap A O) ≤ Ideal.span (Set.singleton (algebraMap A O g)) := by
    apply Ideal.map_le_iff_le_comap.mpr
    unfold J
    rw [hp]
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx|hx
    · have hx' : x = τ := hx
      subst x
      change F τ ∈ Ideal.span (Set.singleton (F g))
      rw [hτ₀]
      exact Ideal.zero_mem _
    · have hx' : x = g := Set.mem_singleton_iff.mp hx
      subst x
      exact Ideal.mem_span_singleton_self _
  let f : B →ₐ[A] O := Ideal.affineBlowupLift J g S hI hg
  have hfw : f w = 0 := by
    have hh := Ideal.algebraMap_mul_algHom_divBy f hτ
    change F g * f w = F τ at hh
    exact hg ((hh.trans hτ₀).trans (mul_zero (F g)).symm)
  have hPair : J = Ideal.span ({g,τ} : Set A) :=
    hp.trans (congrArg Ideal.span (Set.pair_comm τ g))
  have hA : (J.affineBlowup g S) =
      (Polynomial.aeval (TauCeti.Localization.divBy τ g : S)).range := by
    rw [hPair,Ideal.affineBlowup_span_pair_eq_adjoin]
    exact Algebra.adjoin_singleton_eq_range_aeval A _
  let Q : A[X] →ₐ[A] B := Polynomial.aeval w
  have hQ : Function.Surjective Q := by
    intro z
    have hz : (z : S) ∈ (Polynomial.aeval (TauCeti.Localization.divBy τ g : S)).range :=
      (congrArg (fun L : Subalgebra A S => (z : S) ∈ L) hA).mp z.property
    obtain ⟨p,hp₀⟩ := (Polynomial.aeval (TauCeti.Localization.divBy τ g : S)).mem_range.mp hz
    refine ⟨p,Subtype.ext ?_⟩
    exact (Polynomial.aeval_algHom_apply (J.affineBlowup g S).val w p).symm.trans hp₀
  have hQX : Q Polynomial.X = w := Polynomial.aeval_X _
  have hQC (x : A) : Q (Polynomial.C x) = ψ x := Polynomial.aeval_C _ _
  have hrel : ψ g * w = ψ τ := alpha_actual_second_ratio_relation U g τ hτ
  have hdecomp (p : A[X]) : Q p.divX * w + ψ (p.coeff 0) = Q p := by
    rw [← hQX,← hQC,← map_mul,← map_add,Polynomial.divX_mul_X_add]
  have hread (p : A[X]) : f (Q p) = F (p.coeff 0) := by
    rw [← hdecomp p,map_add,map_mul,hfw,mul_zero,zero_add]
    exact f.commutes (p.coeff 0)
  have hfk : RingHom.ker f.toRingHom = Ideal.span (Set.singleton w) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨p,rfl⟩ := hQ z
      have hp₀ : F (p.coeff 0) = 0 := (hread p).symm.trans (RingHom.mem_ker.mp hz)
      have hp₁ : p.coeff 0 ∈ M := hk ▸ RingHom.mem_ker.mpr hp₀
      obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp hp₁
      refine Ideal.mem_span_singleton'.mpr ⟨Q p.divX + ψ b * ψ g,?_⟩
      calc
        _ = Q p.divX * w + ψ b * (ψ g * w) := by rw [add_mul,mul_assoc]
        _ = Q p.divX * w + ψ b * ψ τ := congrArg (fun y : B => Q p.divX * w + ψ b * y) hrel
        _ = Q p.divX * w + ψ (p.coeff 0) := by rw [← map_mul,hb]
        _ = _ := hdecomp p
    · apply Ideal.span_le.mpr
      intro z hz
      have hz' : z = w := Set.mem_singleton_iff.mp hz
      exact RingHom.mem_ker.mpr ((congrArg f hz').trans hfw)
  refine ⟨f.toRingHom,?_,hfk,fun x => f.commutes x⟩
  intro z
  obtain ⟨x,rfl⟩ := hF z
  exact ⟨ψ x,f.commutes x⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
