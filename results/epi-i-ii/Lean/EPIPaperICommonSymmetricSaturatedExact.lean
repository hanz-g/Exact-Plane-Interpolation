import EPIPaperICommonSymmetricSaturatedCover

/-! Multiplication by an arbitrary distinguished subline and exactness on global sections -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

abbrev satMult (j : D.obj ⟶ V) (m : ℕ) (T : X.Modules) :
    (symPow V m ⊗ D.obj) ⊗ T ⟶ symPow V (m+1) ⊗ T :=
  (actual_native_symmetric_line_sheaf_mul j m) ▷ T

theorem sat_exact (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X)
    (m : ℕ) : ∃ y : satMult j m L.obj ≫ project q (m+1) L.obj = 0,
      (ShortComplex.mk _ _ y).ShortExact := by
  let A := SaturatedChart j q L.obj
  obtain ⟨h,t⟩ := actual_native_symmetric_line_sheaf_shortExact j q _
    (saturated_cover a L) (fun c : A => c.affine) (fun _ => Bool)
    (fun c => c.pair) (fun _ => false) (fun c => c.line.section₀)
    (fun c => c.good.includes) (fun c => c.line.frame)
    (fun c => c.good.onto) (fun c => c.good.kernel) m
  have : (tensorRight L.obj).IsEquivalence := by
    rw [← L.tensorRightDualEquivalence_inverse]
    infer_instance
  exact ⟨_,t.map_of_exact (tensorRight L.obj)⟩

theorem sat_lift (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X)
    (s : Γ(symPow V (m+1) ⊗ L.obj,⊤)) :
    (project q (m+1) L.obj).app ⊤ s = 0 ↔
      ∃! t, (satMult j m L.obj).app ⊤ t = s := by
  obtain ⟨y,h⟩ := sat_exact a L m
  have e := h.exact.map_of_mono_of_preservesKernel
    (sectionsFunctor (⊤ : X.Opens)) h.mono_f inferInstance
  have : Mono (satMult j m L.obj) := h.mono_f
  have inj := (ModuleCat.mono_iff_injective
    ((sectionsFunctor (⊤ : X.Opens)).map (satMult j m L.obj))).mp
      ((sectionsFunctor (⊤ : X.Opens)).map_mono (satMult j m L.obj))
  have p := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp e s
  constructor
  · intro hs
    obtain ⟨t,ht⟩ := p.mp hs
    exact ⟨t,ht,fun r hr => inj (hr.trans (Eq.symm ht))⟩
  exact fun v => p.mpr (by obtain ⟨t,ht,_⟩ := v; exact ⟨t,ht⟩)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
