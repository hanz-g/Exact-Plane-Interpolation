module

public import EPINativeSymmetricLineQuotient
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Data.Finsupp.Basic
import all TauCeti.Algebra.Category.ModuleCat.SymmetricPower.Basic
import all TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

public section
/-! Exact coefficient shift by an actual distinguished line in a
native symmetric algebra. The monomial bases are the library's actual
homogeneous bases. In every degree and over every commutative coefficient
ring, multiplication inserts one copy of the distinguished basis index.
Thus the precise ideal-power coefficient conditions before and after
division are equivalent, including all coefficients outside the image
of the index insertion (which are zero). -/
namespace EPI.NativeSymmetricLineWeightedCoefficients
open CategoryTheory EPI.NativeSymmetricLineQuotient
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
set_option autoImplicit false
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {ι : Type v}

/-- The actual native line multiplication inserts one distinguished
index into the homogeneous monomial basis. -/
theorem actual_native_symmetric_line_mul_basis
    {V : ModuleCat.{u} R} (b : Module.Basis ι R V) (i : ι) (n : ℕ) (s : Sym ι n) :
    actual_native_symmetric_line_mul b i n (b.symmetricAlgebraHomogeneous n s) =
      b.symmetricAlgebraHomogeneous (n + 1) (Sym.cons i s) := by
  apply Subtype.ext
  change (actual_native_symmetric_line_mul b i n (b.symmetricAlgebraHomogeneous n s)).val =
    ((b.symmetricAlgebraHomogeneous (n + 1) (Sym.cons i s)) : SymmetricAlgebra R V)
  let g : ι → SymmetricAlgebra R V := fun j ↦ SymmetricAlgebra.ι R V (b j)
  have h₀ : ((b.symmetricAlgebraHomogeneous n s) : SymmetricAlgebra R V) =
      ((s : Multiset ι).map g).prod :=
    b.coe_symmetricAlgebraHomogeneous_apply n s
  have h₁ : ((b.symmetricAlgebraHomogeneous (n + 1) (Sym.cons i s)) : SymmetricAlgebra R V) =
      g i * ((s : Multiset ι).map g).prod := by
    rw [Module.Basis.coe_symmetricAlgebraHomogeneous_apply, Sym.coe_cons,
      Multiset.map_cons, Multiset.prod_cons]
  exact (actual_native_symmetric_line_mul_coe b i n (b.symmetricAlgebraHomogeneous n s)).trans
    ((congrArg (fun z : SymmetricAlgebra R V ↦ z * g i) h₀).trans
      ((mul_comm (((s : Multiset ι).map g).prod) (g i)).trans h₁.symm))

/-- Readback of all coefficients of the actual native multiplication,
in the actual homogeneous monomial bases, not a chosen polynomial model. -/
theorem actual_native_symmetric_line_mul_repr
    {V : ModuleCat.{u} R} (b : Module.Basis ι R V) (i : ι) (n : ℕ)
    (x : V.symmetricPower n) :
    (b.symmetricAlgebraHomogeneous (n + 1)).repr (actual_native_symmetric_line_mul b i n x) =
      Finsupp.mapDomain (fun s : Sym ι n ↦ Sym.cons i s)
        ((b.symmetricAlgebraHomogeneous n).repr x) := by
  let B₀ := b.symmetricAlgebraHomogeneous n
  let B₁ := b.symmetricAlgebraHomogeneous (n + 1)
  let m := actual_native_symmetric_line_mul b i n
  let f : Sym ι n → Sym ι (n + 1) := Sym.cons i
  have h : B₁.repr.toLinearMap.comp m.hom =
      (Finsupp.lmapDomain R R f).comp B₀.repr.toLinearMap := by
    apply B₀.ext
    intro s
    change B₁.repr (m (B₀ s)) = Finsupp.mapDomain f (B₀.repr (B₀ s))
    rw [show m (B₀ s) = B₁ (f s) from actual_native_symmetric_line_mul_basis b i n s]
    simp only [Module.Basis.repr_self, Finsupp.mapDomain_single]
  exact LinearMap.congr_fun h x

/-- Exact shift of literal coefficient divisibility on division by the
distinguished line. The post-multiplication condition of order q(l)
on each coefficient with l distinguished factors is exactly the
pre-multiplication condition of order q(l+1). This permits arbitrary
actual coefficient ideal J and arbitrary orders q. -/
theorem actual_native_symmetric_line_mul_weighted_coeff_iff
    {V : ModuleCat.{u} R} [DecidableEq ι] (b : Module.Basis ι R V) (i : ι)
    (J : Ideal R) (q : ℕ → ℕ) (n : ℕ) (x : V.symmetricPower n) :
    (∀ s : Sym ι (n + 1),
      (b.symmetricAlgebraHomogeneous (n + 1)).repr
          (actual_native_symmetric_line_mul b i n x) s ∈
        J ^ (q ((s : Multiset ι).count i))) ↔
    (∀ s : Sym ι n,
      (b.symmetricAlgebraHomogeneous n).repr x s ∈
        J ^ (q ((s : Multiset ι).count i + 1))) := by
  let f : Sym ι n → Sym ι (n + 1) := Sym.cons i
  have hi : Function.Injective f := fun s t h ↦ (Sym.cons_inj_right i s t).mp h
  have hc (s : Sym ι n) :
      (b.symmetricAlgebraHomogeneous (n + 1)).repr
          (actual_native_symmetric_line_mul b i n x) (Sym.cons i s) =
        (b.symmetricAlgebraHomogeneous n).repr x s := by
    rw [actual_native_symmetric_line_mul_repr]
    exact Finsupp.mapDomain_apply_of_injective hi _ s
  constructor
  · intro h s
    have hs := h (Sym.cons i s)
    rw [hc, Sym.coe_cons, Multiset.count_cons_self] at hs
    exact hs
  · intro h s
    by_cases hs : s ∈ Set.range f
    · obtain ⟨t, rfl⟩ := hs
      change (b.symmetricAlgebraHomogeneous (n + 1)).repr
          (actual_native_symmetric_line_mul b i n x) (Sym.cons i t) ∈
        J ^ (q ((Sym.cons i t : Multiset ι).count i))
      rw [hc, Sym.coe_cons, Multiset.count_cons_self]
      exact h t
    · rw [actual_native_symmetric_line_mul_repr]
      have hz : Finsupp.mapDomain f ((b.symmetricAlgebraHomogeneous n).repr x) s = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ hs
      rw [hz]
      exact Ideal.zero_mem _

end
end EPI.NativeSymmetricLineWeightedCoefficients
