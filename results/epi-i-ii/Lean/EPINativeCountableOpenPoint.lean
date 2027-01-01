import BiranIIInverseChart
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! A genuine rational point over the original field on any integral
scheme locally of finite type, simultaneously in countably many
nonempty opens. The existing countable-denominator theorem is used on a
single actual affine chart containing the generic point. -/
namespace EPI.NativeCountableOpenPoint
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_countable_open_rational_point
    (k : Type u) [Field k] [IsAlgClosed k] [Uncountable k]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p]
    {δ : Type v} [Countable δ]
    (O : δ → X.Opens) (hO : ∀ d, O d ≠ ⊥) :
    ∃ q : Spec (.of k) ⟶ X, q ≫ p = 𝟙 _ ∧
      ∀ d, q (IsLocalRing.closedPoint k) ∈ O d := by
  classical
  have hη (d : δ) : genericPoint X ∈ O d := by
    obtain ⟨y,hy⟩ := (Opens.ne_bot_iff_nonempty (O d)).mp (hO d)
    exact ((genericPoint_spec X).mem_open_set_iff (O d).isOpen).mpr
      ⟨y, Set.mem_univ y, hy⟩
  obtain ⟨U,hU,hηU,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  let : Nonempty U := ⟨⟨genericPoint X,hηU⟩⟩
  let : IsDomain Γ(X,U) := inferInstance
  choose g hLe hMem using
    fun d => hU.exists_basicOpen_le ⟨genericPoint X,hη d⟩ hηU
  have hg (d : δ) : g d ≠ 0 := by
    intro he
    have hh := hMem d
    rw [he, X.basicOpen_zero U] at hh
    exact hh
  let c := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let r := p.appLE ⊤ U (show U ≤ p ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) by
    rw [p.preimage_top]; exact le_top)
  let ρ : k →+* Γ(X,U) := r.hom.comp c.hom
  have hFin : ρ.FiniteType := by
    have hR : r.hom.FiniteType :=
      p.finiteType_appLE (isAffineOpen_top _) hU _
    have hCSurj : Function.Surjective c.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).surjective
    have hC : c.hom.FiniteType := RingHom.FiniteType.of_surjective _ hCSurj
    exact hR.comp hC
  let : Algebra k Γ(X,U) := ρ.toAlgebra
  let : Algebra.FiniteType k Γ(X,U) := hFin
  obtain ⟨a,ha⟩ := BiranII.affine_avoids (K := k) g hg
  let e : Γ(X,U) ⟶ CommRingCat.of k := CommRingCat.ofHom a.toRingHom
  have hGround : hU.fromSpec ≫ p = Spec.map (CommRingCat.ofHom ρ) := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _) hU
      (show U ≤ p ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) by
        rw [p.preimage_top]; exact le_top)
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
    exact h.symm
  have hAlg : CommRingCat.ofHom ρ ≫ e = 𝟙 (CommRingCat.of k) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change a (ρ x) = x
    exact (a.commutes x).trans (Algebra.algebraMap_self_apply x)
  refine ⟨Spec.map e ≫ hU.fromSpec, ?_, ?_⟩
  · rw [Category.assoc, hGround, ← Spec.map_comp, hAlg, Spec.map_id]
  · intro d
    apply hLe d
    let x₀ : ↥(Spec (CommRingCat.of k)) := IsLocalRing.closedPoint k
    change (Spec.map e ≫ hU.fromSpec) x₀ ∈ X.basicOpen (g d)
    rw [Scheme.Hom.comp_apply (Spec.map e) hU.fromSpec x₀]
    change (Spec.map e x₀) ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen (g d)
    rw [hU.fromSpec_preimage_basicOpen]
    change (PrimeSpectrum.comap a.toRingHom (IsLocalRing.closedPoint k)) ∈
      PrimeSpectrum.basicOpen (g d)
    rw [PrimeSpectrum.mem_basicOpen]
    change a (g d) ∉ IsLocalRing.maximalIdeal k
    rw [IsLocalRing.maximalIdeal_eq_bot]
    exact fun h => ha d (Ideal.mem_bot.mp h)

end
end EPI.NativeCountableOpenPoint
