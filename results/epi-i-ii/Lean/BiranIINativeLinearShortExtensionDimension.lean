import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite-dimensional rank-nullity for an actual short extension, and
small numerical transport helpers. No scheme or marking enters here. -/
namespace BiranII.NativeFiniteSchematicUnionHOneDimension
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u w a b c d

theorem actual_linear_short_extension_finite_finrank
    (k : Type u) [Field k]
    {A : Type a} {B : Type b} {C : Type c}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C] [Module.Finite k A] [Module.Finite k C]
    {g : B →ₗ[k] C}
    (h : ∃ i : A →ₗ[k] B,
      Function.Injective i ∧ Function.Exact i g ∧ Function.Surjective g) :
    Module.Finite k B ∧ Module.finrank k B = Module.finrank k A + Module.finrank k C := by
  obtain ⟨i,hi,hex,hs⟩ := h
  let hB : Module.Finite k B := Module.Finite.of_exact hex hs
  let _ : Module.Finite k B := hB
  have hA := (LinearEquiv.ofInjective i hi).finrank_eq
  have hDim := g.finrank_range_add_finrank_ker
  rw [hex.linearMap_ker_eq,LinearMap.range_eq_top.mpr hs,finrank_top,← hA] at hDim
  exact ⟨hB,hDim.symm.trans (Nat.add_comm _ _)⟩

theorem actual_linear_equiv_prod_pi_finite_finrank
    (k : Type u) [Field k] {ι : Type w} [Fintype ι]
    {G : Type a} {A : Type b} {B : ι → Type c}
    [AddCommGroup G] [AddCommGroup A] [∀ i, AddCommGroup (B i)]
    [Module k G] [Module k A] [∀ i, Module k (B i)]
    (e : G ≃ₗ[k] A × (∀ i, B i))
    (hA : Module.Finite k A) (hB : ∀ i, Module.Finite k (B i)) :
    Module.Finite k G ∧ Module.finrank k G =
      Module.finrank k A + ∑ i, Module.finrank k (B i) := by
  let _ : Module.Finite k A := hA
  let _ : ∀ i, Module.Finite k (B i) := hB
  refine ⟨Module.Finite.equiv e.symm,e.finrank_eq.trans ?_⟩
  rw [Module.finrank_prod,Module.finrank_pi_fintype]

theorem actual_linear_cokernel_pi_finite_finrank
    (k : Type u) [Field k] {ι : Type w} [Fintype ι]
    {D : Type d} {B : ι → Type c}
    [AddCommGroup D] [∀ i, AddCommGroup (B i)]
    [Module k D] [∀ i, Module k (B i)]
    (f : D →ₗ[k] (∀ i, B i)) (hB : ∀ i, Module.Finite k (B i)) :
    Module.Finite k ((∀ i, B i) ⧸ LinearMap.range f) ∧
      Module.finrank k ((∀ i, B i) ⧸ LinearMap.range f) +
        Module.finrank k (LinearMap.range f) = ∑ i, Module.finrank k (B i) := by
  let _ : ∀ i, Module.Finite k (B i) := hB
  let _ : Module.Finite k (∀ i, B i) := inferInstance
  exact ⟨inferInstance,(LinearMap.range f).finrank_quotient_add_finrank.trans
    (Module.finrank_pi_fintype k)⟩

theorem actual_linear_short_extension_dimension_of_rank_data
    (k : Type u) [Field k]
    {A : Type a} {B : Type b} {C : Type c}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C]
    {g : B →ₗ[k] C} {r s t : ℕ}
    (h : ∃ i : A →ₗ[k] B,
      Function.Injective i ∧ Function.Exact i g ∧ Function.Surjective g)
    (hA : Module.Finite k A ∧ Module.finrank k A + r = s)
    (hC : Module.Finite k C ∧ Module.finrank k C = t) :
    Module.Finite k B ∧ Module.finrank k B = Module.finrank k A + t ∧
      Module.finrank k B + r = s + t := by
  let _ : Module.Finite k A := hA.1
  let _ : Module.Finite k C := hC.1
  obtain ⟨hB,hD⟩ := actual_linear_short_extension_finite_finrank k h
  have h' : Module.finrank k B = Module.finrank k A + t :=
    hD.trans (congrArg (fun x : ℕ => Module.finrank k A + x) hC.2)
  refine ⟨hB,h',?_⟩
  calc
    _ = (Module.finrank k A + t) + r := congrArg (fun x : ℕ => x + r) h'
    _ = (Module.finrank k A + r) + t := by ac_rfl
    _ = _ := congrArg (fun x : ℕ => x + t) hA.2

end
end BiranII.NativeFiniteSchematicUnionHOneDimension
