import EPIPaperICommonSymmetricKernel

/-! Keep the structural base-field action on both W and its top image. Field-linear injection follows from predecessor vanishing. -/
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
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

variable (K : Type u) [Field K] [X.Over (Spec (CommRingCat.of K))]

def sections (j : 𝟙_ X.Modules ⟶ V) (q : V ⟶ W) (I : X.IdealSheafData)
    (u : ℕ → ℕ) (m : ℕ) (T : X.Modules) : Submodule K Γ(symPow V m ⊗ T,⊤) where
  carrier := weighted j q I u m T
  zero_mem' := (weighted j q I u m T).zero_mem
  add_mem' := (weighted j q I u m T).add_mem
  smul_mem' := fun r _ t => (weighted j q I u m T).smul_mem (baseRingToGlobalSections K X r) t

def linear (f : V ⟶ W) : Γ(V,⊤) →ₗ[K] Γ(W,⊤) where
  toFun := f.app ⊤
  map_add' := map_add (f.app ⊤).hom
  map_smul' := fun r x => f.app_smul (baseRingToGlobalSections K X r) x

def highest (j : 𝟙_ X.Modules ⟶ V) (q : V ⟶ W) (I : X.IdealSheafData)
    (u : ℕ → ℕ) (m : ℕ) (T : X.Modules) :
    sections K j q I u m T →ₗ[K] Γ(symPow W m ⊗ T,⊤) :=
  (linear K (project q m T)).domRestrict _

abbrev image (j : 𝟙_ X.Modules ⟶ V) (q : V ⟶ W) (I : X.IdealSheafData)
    (u : ℕ → ℕ) (m : ℕ) (T : X.Modules) : Submodule K Γ(symPow W m ⊗ T,⊤) :=
  LinearMap.range (highest K j q I u m T)

theorem highest_injective (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X)
    (I : X.IdealSheafData) {u : ℕ → ℕ} (d : Monotone u)
    (h : sections K j q I u m L.obj = ⊥) :
    Function.Injective (highest K j q I u (m+1) L.obj) := by
  have v : weighted j q I u m L.obj = ⊥ :=
    (Submodule.eq_bot_iff _).mpr (fun s hs => (Submodule.eq_bot_iff _).mp h s hs)
  apply (injective_iff_map_eq_zero _).mpr
  intro s r
  exact Subtype.ext (weighted_bot a L I d v s.property r)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
