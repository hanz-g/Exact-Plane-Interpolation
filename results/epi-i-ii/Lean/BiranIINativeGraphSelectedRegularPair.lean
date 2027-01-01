import BiranIINativeGraphNamedCutRegularPair
import BiranIINativeFlatRegularPair
import Mathlib.RingTheory.Flat.Stability

/-! On the same physical marked graph chart, the original coefficient
cut and then the actual selected flat residue field preserve the ordered
graph pair in the two literal quotient/tensor maps. Neither the first
quotient map nor an invented polynomial model is assumed flat. -/
namespace BiranII.NativeGraphSelectedRegularPair
open BiranII.SecondPhysicalGraphQuotientCoeff BiranII.NativeGraphNamedCutRegularPair
open BiranII.NativeFlatRegularPair
open scoped nonZeroDivisors TensorProduct
set_option autoImplicit false
noncomputable section
universe u


theorem actual_native_graph_selected_regular_pair
    {C B k : Type u} [CommRing C] [CommRing B] [Field k]
    (φ : P C →+* B) (hφ : φ.Flat) (c : C →+* B)
    (hCoeff : φ.comp (MvPolynomial.C : C →+* P C) = c)
    (τ : C) (q : Fin 2 → C) (J : Ideal B)
    (hJ : J = (RingHom.ker (MvPolynomial.eval q)).map φ) :
    let L : Ideal C := Ideal.span ({τ} : Set C)
    let JB : Ideal B := Ideal.span ({c τ} : Set B)
    let K := C ⧸ L
    let B₀ := B ⧸ JB
    let f : B →+* B₀ := Ideal.Quotient.mk JB
    let gh : L.map c = JB := by
      change (Ideal.span ({τ} : Set C)).map c = _
      rw [Ideal.map_span,Set.image_singleton]
    let g : K →+* B₀ := Ideal.quotientMap JB c (Ideal.map_le_iff_le_comap.mp gh.le)
    ∀ (α : K →+* k) (_hFlat : α.Flat),
    let _ : Algebra K k := α.toAlgebra
    let _ : Algebra K B₀ := g.toAlgebra
    let T := B₀ ⊗[K] k
    let JT := (J.map f).map (algebraMap B₀ T)
    let x (i : Fin 2) := algebraMap B₀ T (f (φ (MvPolynomial.X i - MvPolynomial.C (q i))))
    Ideal.span ({x 0,x 1} : Set T) = JT ∧
      x 0 ∈ T⁰ ∧ x 1 ∈ T⁰ ∧
      Ideal.Quotient.mk (Ideal.span ({x 0} : Set T)) (x 1) ∈
        (T ⧸ Ideal.span ({x 0} : Set T))⁰ := by
  intro L JB K B₀ f gh g α hFlat algk algB T JT x
  let _ : Algebra (P C) B := φ.toAlgebra
  let _ : Module.Flat (P C) B := RingHom.flat_algebraMap_iff.mp hφ
  let _ : Algebra K k := algk
  let _ : Algebra K B₀ := algB
  let _ : Module.Flat K k := RingHom.flat_algebraMap_iff.mp hFlat
  let _ : Module.Flat B₀ T := Module.Flat.baseChange K B₀ k
  have hK : (parameterIdeal L).map (algebraMap (P C) B) = JB := by
    change (L.map (MvPolynomial.C : C →+* P C)).map φ = JB
    rw [Ideal.map_map,hCoeff,gh]
  let a (i : Fin 2) : B₀ := f (φ (MvPolynomial.X i - MvPolynomial.C (q i)))
  obtain ⟨hI,h0,h1,h01⟩ := actual_native_graph_named_cut_regular_pair L q J hJ JB hK
  have hI' : Ideal.span ({a 0,a 1} : Set B₀) = J.map f := hI
  obtain ⟨h0',h1',h01'⟩ := actual_native_flat_mapped_regular_pair (B := T) (a 0) (a 1) h0 h1 h01
  have hT : Ideal.span ({x 0,x 1} : Set T) = JT := by
    change _ = (J.map f).map (algebraMap B₀ T)
    rw [← hI',Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  exact ⟨hT,h0',h1',h01'⟩

end
end BiranII.NativeGraphSelectedRegularPair
