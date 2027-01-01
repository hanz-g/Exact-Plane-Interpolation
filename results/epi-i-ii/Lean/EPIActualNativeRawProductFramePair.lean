import EPIActualNativeNormalizedProductOverlapData

/-! Freeze a single raw frame pair and specialize the already known universal
normalized transition by setting the replacement frame to the lower ambient
frame and its coefficient to one. This avoids unfolding a concrete sheaf in
the proof of the record's transition field. -/
noncomputable section
namespace EPI.ActualNativeProductFrameReplacement
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

structure NativeRawProductFramePair {X : Scheme.{u}}
    (A B : X.Modules) (H : X.Opens) where
  ambient : O H.toScheme ≅ A.restrict H.ι
  target : O H.toScheme ≅ B.restrict H.ι

variable {X : Scheme.{u}} {A B : X.Modules} {H : X.Opens} {q : ℕ}

def NativeRawProductFramePair.replaced (P : NativeRawProductFramePair A B H)
    (c : O H.toScheme ≅ A.restrict H.ι) : O H.toScheme ≅ B.restrict H.ι :=
  replaceNativeProductHorizontalFrame P.ambient c P.target

def normalizedOverlapDataOfUniversalTransition
    (P₀ P₁ : NativeRawProductFramePair A B H) (z : Γ(H.toScheme,⊤))
    (h : ∀ c₀ c₁ : O H.toScheme ≅ A.restrict H.ι, ∀ r : Γ(H.toScheme,⊤),
      c₁.hom = (O H.toScheme).globalSectionsSmul r ≫ c₀.hom →
        (P₁.replaced c₁).hom = (O H.toScheme).globalSectionsSmul (z^q*r) ≫ (P₀.replaced c₀).hom) :
    NativeNormalizedProductOverlapData A B H q := by
  have h₁ : P₀.ambient.hom = (O H.toScheme).globalSectionsSmul (1 : Γ(H.toScheme,⊤)) ≫ P₀.ambient.hom :=
    ((congrArg (fun g => g ≫ P₀.ambient.hom) (globalSectionsSmul_one (O H.toScheme))).trans
      (Category.id_comp _)).symm
  have h₂ := h P₀.ambient P₀.ambient 1 h₁
  rw [mul_one] at h₂
  exact ⟨P₀.ambient,P₁.ambient,P₀.target,P₁.target,z,h₂⟩

end EPI.ActualNativeProductFrameReplacement
