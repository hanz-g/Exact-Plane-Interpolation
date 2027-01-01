import EPIPaperICommonAdjointActualPrime094
import EPIPaperICommonAdjointPolarization094

/-! II 10.2 and 10.4. A small image splits an extension by descent. -/

namespace EPI.Incidence.Adjoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open EPI.Incidence.SurfaceTrace
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open Scheme.IdealSheafData TopologicalSpace
open EPI.ExtRow

section
/-! Paper II, Lemmas 10.2 and 10.4. Zero scheme and degree zero case of a line morphism. -/
variable [IsIntegral X] (A L : InvertibleSheaf X) (u : A.obj ⟶ L.obj)

theorem actual_zeros (n : u ≠ 0) :
    ∃ c : (A.twistedToUnit L u).imageIdealSheaf.IsEffectiveCartier,
      (mk c.toInvertibleSheaf)⁻¹ = mk L * (mk A)⁻¹ := by
  let t := A.twistedToUnit L u
  let M := A.tensorProduct L.dual
  have nt : t ≠ 0 := (A.twistedToUnit_eq_zero_iff L u).not.mpr n
  have := M.mono_of_ne_zero_to_unit t nt
  let c := M.isEffectiveCartier_imageIdealSheaf t
  have e : mk c.toInvertibleSheaf = mk M := mk_eq_mk_iff.mpr ⟨t.imageIdealSheafIso.symm⟩
  refine ⟨c,?_⟩
  rw [e,show M = A.tensorProduct L.dual from rfl,LineBundleClass.mk_tensorProduct,
    ← LineBundleClass.inv_mk,mul_inv,inv_inv,mul_comm]

include K in
theorem line_is_iso [X.IsProjectiveOver K] (n : u ≠ 0) (e : mk L = mk A) :
    IsIso u := by
  obtain ⟨i⟩ := mk_eq_mk_iff.mp e
  have nz : u ≫ i.hom ≠ 0 := by
    intro h
    apply n
    exact (cancel_mono i.hom).mp (h.trans zero_comp.symm)
  have : IsIso (u ≫ i.hom) := (u ≫ i.hom).isIso_of_ne_zero_of_isField_of_isInvertible
    (isField_of_universallyClosed K (X ↘ Spec (.of K))) nz
  exact IsIso.of_isIso_comp_right u i.hom
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Each division lowers the degree strictly. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (H : Polarization K W)

include d in
theorem peel_step (A B L : InvertibleSheaf X) (P : ExtRow A.obj B.obj)
    (f : P.E ⟶ L.obj) (n : P.i ≫ f ≠ 0)
    (neg : classIntersectionNumber K X (mk L * (mk B)⁻¹) (mk L * (mk A)⁻¹) < 0) :
    ∃ (M : InvertibleSheaf X) (g : P.E ⟶ M.obj), P.i ≫ g ≠ 0 ∧
      H.deg (Additive.ofMul (mk M)) < H.deg (Additive.ofMul (mk L)) := by
  obtain ⟨c,hc⟩ := actual_zeros A L _ n
  rw [← hc] at neg
  obtain ⟨J,hJ,j,e,r⟩ := actual_component d _ c _ neg
  rw [classIntersectionNumber_comm] at r
  obtain ⟨g,ng⟩ := divide_map d.le j A B L P f r n e
  refine ⟨_,g,ng,?_⟩
  have z : Additive.ofMul (mk j.toInvertibleSheaf)⁻¹ ≠ 0 := by
    intro h
    change (mk j.toInvertibleSheaf)⁻¹ = 1 at h
    rw [h] at r
    have k := meet_minus (K:=K) d.le 0 0 (Additive.ofMul (mk L * (mk B)⁻¹))
    rw [sub_self,sub_self] at k
    exact r.ne k
  have s := H.pos _ (Scheme.ofMul_inv_mk_toInvertibleSheaf_mem_effectiveClasses j) z
  change 0 < H.deg (-Additive.ofMul (mk j.toInvertibleSheaf)) at s
  rw [map_neg] at s
  rw [LineBundleClass.mk_tensorProduct]
  change H.deg (Additive.ofMul (mk j.toInvertibleSheaf) + Additive.ofMul (mk L)) < _
  rw [map_add]
  omega
end

section
/-! Paper II, Lemmas 10.2 and 10.4. A small line image forces a splitting. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (H : Polarization K W)
  (A B : InvertibleSheaf X) (P : ExtRow A.obj B.obj)
  (nef : ∀ a : Additive (LineBundleClass X), a ∈ X.effectiveClasses →
    0 ≤ classIntersectionNumber K X a.toMul (mk B * (mk A)⁻¹))
  (big : 0 < classIntersectionNumber K X (mk B * (mk A)⁻¹) (mk B * (mk A)⁻¹))

include d H nef big in
theorem small_retract (L : InvertibleSheaf X) (f : P.E ⟶ L.obj) (n : P.i ≫ f ≠ 0)
    (low : 2 * (H.deg (Additive.ofMul (mk L)) - H.deg (Additive.ofMul (mk A))) ≤
      H.deg (Additive.ofMul (mk B)) - H.deg (Additive.ofMul (mk A))) :
    ∃ u : P.E ⟶ A.obj, P.i ≫ u = 𝟙 _ := by
  suffices ∀ m : ℕ, H.deg (Additive.ofMul (mk L)) - H.deg (Additive.ofMul (mk A)) <
      (m : ℤ) → ∃ u : P.E ⟶ A.obj, P.i ≫ u = 𝟙 _ by
    exact this ((H.deg (Additive.ofMul (mk L)) - H.deg (Additive.ofMul (mk A))).toNat+1)
      (by omega)
  intro m
  induction m generalizing L
  all_goals
    intro hm
    obtain ⟨c,hc⟩ := actual_zeros A L _ n
    have eff : Additive.ofMul (mk L) - Additive.ofMul (mk A) ∈ X.effectiveClasses := by
      change Additive.ofMul (mk L * (mk A)⁻¹) ∈ _
      rw [← hc]
      exact Scheme.ofMul_inv_mk_toInvertibleSheaf_mem_effectiveClasses c
    by_cases z : Additive.ofMul (mk L) - Additive.ofMul (mk A) = 0
    · have e : mk L = mk A := congrArg Additive.toMul (sub_eq_zero.mp z)
      have := line_is_iso (K:=K) A L _ n e
      exact ⟨f ≫ inv (P.i ≫ f),by rw [← Category.assoc,IsIso.hom_inv_id]⟩
    have hd := H.pos _ eff z
    rw [map_sub] at hd
    try omega
  · rename_i m ih
    have p := small_positive d.le H (b:=Additive.ofMul (mk B) - Additive.ofMul (mk A))
      eff z (by rw [map_sub,map_sub]; exact low) (nef _ eff) big
    rw [sub_sub_sub_cancel_right] at p
    have neg : classIntersectionNumber K X (mk L * (mk B)⁻¹) (mk L * (mk A)⁻¹) < 0 := by
      rw [classIntersectionNumber_comm]
      change meet K (Additive.ofMul (mk L) - Additive.ofMul (mk A))
        (Additive.ofMul (mk L) - Additive.ofMul (mk B)) < 0
      rw [meet_sub (K:=K) d.le] at p ⊢
      omega
    obtain ⟨M,g,ng,r⟩ := peel_step d H A B L P f n neg
    exact ih M g ng (by omega) (by omega)
end

end
end EPI.Incidence.Adjoint
