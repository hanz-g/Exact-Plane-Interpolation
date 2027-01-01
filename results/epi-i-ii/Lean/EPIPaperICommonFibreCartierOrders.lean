import EPIPaperICommonFibreBinaryCoordinates

/-! I, A. Contraction from the generic fibre for a marked Cartier section, without integrality of the ambient ring. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! Weighted jets on the generic fibre descend as soon as the marker powers are saturated over the base. -/
open scoped nonZeroDivisors
variable {A L : Type u} [CommRing A] [IsDomain A] [Field L]
  [Algebra A L] [IsFractionRing A L] [X.Over (Spec (.of A))] [Y.Over (Spec (.of L))]
  {t : Γ(X,U)} {w : ℕ → ℕ}
  (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of A))
    (Spec.map (CommRingCat.ofHom (algebraMap A L))))
include H

theorem descend_flag (h : IsAffineOpen U) {I : Ideal Γ(X,U)}
    (saturated : ∀ a : A, a ≠ 0 → ∀ n : ℕ, ∀ x : Γ(X,U),
      ((X.baseRingToStructurePresheaf A).app (op U)).hom a * x ∈ I^n → x ∈ I^n)
    {v : Fin (m+1) → Γ(X,U)}
    (z : (g.app U).hom ∘ v ∈ flag (I.map (g.app U).hom) w m) :
    v ∈ flag I w m := by
  let : Algebra A Γ(X,U) :=
    ((X.baseRingToStructurePresheaf A).app (op U)).hom.toAlgebra
  let : Algebra L Γ(Y,g ⁻¹ᵁ U) :=
    ((Y.baseRingToStructurePresheaf L).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
  let : Algebra Γ(X,U) Γ(Y,g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra A Γ(Y,g ⁻¹ᵁ U) :=
    ((g.app U).hom.comp (algebraMap A Γ(X,U))).toAlgebra
  have : IsScalarTower A Γ(X,U) Γ(Y,g ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U H.toCommSq
  have po : Algebra.IsPushout A L Γ(X,U) Γ(Y,g ⁻¹ᵁ U) :=
    CommRingCat.isPushout_iff_isPushout.mp
      (Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H h)
  let M := Algebra.algebraMapSubmonoid Γ(X,U) A⁰
  have : IsLocalization M Γ(Y,g ⁻¹ᵁ U) :=
    (Algebra.isLocalization_iff_isPushout A⁰ L).mpr (by rw [Algebra.IsPushout.comm]; exact po)
  intro i
  have h₁ : algebraMap Γ(X,U) Γ(Y,g ⁻¹ᵁ U) (v i) ∈
      I.map (algebraMap Γ(X,U) Γ(Y,g ⁻¹ᵁ U)) ^ w i.val := z i
  rw [← Ideal.map_pow,IsLocalization.algebraMap_mem_map_algebraMap_iff M] at h₁
  obtain ⟨_,⟨a,ha,rfl⟩,he⟩ := h₁
  exact saturated a (mem_nonZeroDivisors_iff_ne_zero.mp ha) (w i.val) (v i) he
end

section
/-! Evaluation at a marked section retracts the base ring. On a chart containing the section, the kernel is the actual ideal of the mark. -/
variable {A : Type u} [CommRing A] [X.Over (Spec (.of A))]
  (σ : Spec (.of A) ⟶ X) (sσ : σ ≫ (X ↘ Spec (.of A)) = 𝟙 _)
  (inside : ⊤ ≤ σ ⁻¹ᵁ U)

def evaluate (r : ⊤ ≤ σ ⁻¹ᵁ U) : Γ(X,U) →+* A :=
  (Scheme.ΓSpecIso (.of A)).hom.hom.comp (σ.appLE U ⊤ r).hom

include sσ in
theorem evaluate_base (a : A) :
    evaluate σ inside (((X.baseRingToStructurePresheaf A).app (op U)).hom a) = a := by
  have w : (X ↘ Spec (.of A)).appLE ⊤ U le_top ≫ σ.appLE U ⊤ inside = 𝟙 _ := by
    refine (Scheme.Hom.appLE_comp_appLE σ (X ↘ Spec (.of A)) ⊤ U ⊤ le_top inside).trans ?_
    have e : ∀ (f : Spec (.of A) ⟶ Spec (.of A)), f = 𝟙 _ →
        ∀ h, f.appLE ⊤ ⊤ h = 𝟙 _ := by
      rintro _ rfl _
      exact ((𝟙 (Spec (.of A)) : Spec (.of A) ⟶ Spec (.of A))).appLE_eq_app.trans
        (Scheme.Hom.id_app ⊤)
    exact e _ sσ _
  have r : (X.baseRingToStructurePresheaf A).app (op U) ≫
      σ.appLE U ⊤ inside ≫ (Scheme.ΓSpecIso (.of A)).hom = 𝟙 _ := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,Category.assoc,← Category.assoc _ (σ.appLE _ _ _),
      w,Category.id_comp,Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom r a

omit [X.Over (Spec (.of A))] in
theorem evaluate_kernel [QuasiCompact σ] (h : IsAffineOpen U) :
    σ.ker.ideal ⟨U,h⟩ = RingHom.ker (evaluate σ inside) := by
  rw [σ.ker_apply]
  ext x
  rw [RingHom.mem_ker,RingHom.mem_ker,evaluate,RingHom.comp_apply,
    map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).hom).injective]
  have e : ∀ (W : (Spec (.of A)).Opens) (hw : W = σ ⁻¹ᵁ U),
      σ.app U x = 0 ↔ σ.appLE U W hw.le x = 0 := by
    rintro _ rfl
    rw [σ.appLE_eq_app]
  exact e _ (top_unique inside).symm
end

section
/-! Every thickening of a principal Cartier section over a domain has torsion-free functions over the base, even on a reducible total space. -/
theorem powers_saturated {R A : Type*} [CommRing R] [CommRing A] [IsDomain A]
    (ρ : R →+* A) {t : R} (reg : IsSMulRegular R t)
    (ker : RingHom.ker ρ = Ideal.span {t}) {a : R} (ha : ρ a ≠ 0)
    (n : ℕ) (x : R) (h : a * x ∈ RingHom.ker ρ ^ n) :
    x ∈ RingHom.ker ρ ^ n := by
  rw [ker,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h ⊢
  have ht : ρ t = 0 := RingHom.mem_ker.mp (ker.ge (Ideal.mem_span_singleton_self _))
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    obtain ⟨z,hz⟩ := h
    rw [pow_succ',mul_assoc] at hz
    have e := congrArg ρ hz
    rw [map_mul,map_mul,ht,zero_mul] at e
    have hx : x ∈ RingHom.ker ρ := RingHom.mem_ker.mpr ((mul_eq_zero.mp e).resolve_left ha)
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp (ker.le hx)
    rw [mul_left_comm] at hz
    have h' : a * y = t^n * z := reg hz
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y ⟨z,h'⟩)

variable {A : Type u} [CommRing A] [IsDomain A] [X.Over (Spec (.of A))]
  (σ : Spec (.of A) ⟶ X) (sσ : σ ≫ (X ↘ Spec (.of A)) = 𝟙 _)
  (inside : ⊤ ≤ σ ⁻¹ᵁ U)

include inside sσ in
theorem section_saturated [QuasiCompact σ] (h : IsAffineOpen U)
    (cart : σ.ker.IsEffectiveCartier) {t : Γ(X,U)}
    (ht : σ.ker.ideal ⟨U,h⟩ = Ideal.span {t})
    (a : A) (ha : a ≠ 0) (n : ℕ) (x : Γ(X,U))
    (w : ((X.baseRingToStructurePresheaf A).app (op U)).hom a * x ∈
      σ.ker.ideal ⟨U,h⟩ ^ n) : x ∈ σ.ker.ideal ⟨U,h⟩ ^ n := by
  have reg := cart.isSMulRegular_of_ideal_eq_span_singleton ht
  rw [evaluate_kernel σ inside h] at w ht ⊢
  apply powers_saturated _ reg ht _ n x w
  rwa [evaluate_base σ sσ]
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
