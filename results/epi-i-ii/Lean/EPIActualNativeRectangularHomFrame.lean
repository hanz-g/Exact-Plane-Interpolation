import EPIActualNativeLinearHomFrameOverlapQuotient
import EPIActualNativeDirectSubopenFrameTransition
import EPISchemeNativeCoverRectangularFrameTransitions
import EPISchemeNativeCoverFrameCocycleIso

/-! Derive the native Hom gluer on a rectangular atlas from three
frames on each cell. Everything at a given edge is over its *same*
intersection, and the model transition is precisely b/a. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativeLaurentChartReadback EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.NativeRectangularHomFrame
universe u
variable {X : Scheme.{u}} {I J : Type u} {C : I × J → X.Opens}

private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
abbrev FrameAt (M : X.Modules) (U : X.Opens) :=
  O U.toScheme ≅ M.restrict U.ι

structure Frames (C : I × J → X.Opens) (A B D : X.Modules) where
  source : ∀ p, FrameAt A (C p)
  target : ∀ p, FrameAt B (C p)
  model : ∀ p, FrameAt D (C p)

variable {A B D : X.Modules} (F : Frames C A B D)

abbrev meet (p p' : I × J) := C p ⊓ C p'
abbrev EdgeRing (p p' : I × J) := Γ((meet (C := C) p p').toScheme,⊤)
private abbrev j₀ (p p' : I × J) : meet (C := C) p p' ⟶ C p := homOfLE inf_le_left
private abbrev j₁ (p p' : I × J) : meet (C := C) p p' ⟶ C p' := homOfLE inf_le_right

structure Edge (p p' : I × J) (a b c : (EdgeRing (C := C) p p')ˣ) : Prop where
  source : (restrictNativeFrame A (j₁ p p') (F.source p')).hom =
    (O (meet (C := C) p p').toScheme).globalSectionsSmul (↑a : EdgeRing (C := C) p p') ≫
      (restrictNativeFrame A (j₀ p p') (F.source p)).hom
  target : (restrictNativeFrame B (j₁ p p') (F.target p')).hom =
    (O (meet (C := C) p p').toScheme).globalSectionsSmul (↑b : EdgeRing (C := C) p p') ≫
      (restrictNativeFrame B (j₀ p p') (F.target p)).hom
  model : (nativeDirectSubopenFrame (show meet (C := C) p p' ≤ C p' from inf_le_right)
    D (F.model p')).hom =
    (O (meet (C := C) p p').toScheme).globalSectionsSmul (↑c : EdgeRing (C := C) p p') ≫
      (nativeDirectSubopenFrame (show meet (C := C) p p' ≤ C p from inf_le_left)
        D (F.model p)).hom

abbrev EdgeMatches (p p' : I × J) : Prop :=
  ∃ a b c : (EdgeRing (C := C) p p')ˣ, Edge F p p' a b c ∧ a⁻¹ * b = c

def homFrames : NativeCoverFrames C (nativeLinearHomModuleSheaf A B) where
  frame p := nativeLinearHomFrameSection A B (C p) (F.source p) (F.target p)
  basis p := native_linearHom_frame_section_is_basis A B (C p) (F.source p) (F.target p)

def modelFrames : NativeCoverFrames C D where
  frame p := ambientCompatibleFrameSection D (C p) (F.model p)
  basis p := ambientCompatibleFrameSection_bijective D (C p) (F.model p)

private theorem scalar_agrees {p p' : I × J} (e : EdgeMatches F p p') :
    let U := meet (C := C) p p'
    ∃ r : Γ(X,U), (homFrames F).on p' U inf_le_right = r • (homFrames F).on p U inf_le_left ∧
      (modelFrames F).on p' U inf_le_right = r • (modelFrames F).on p U inf_le_left := by
  obtain ⟨a,b,c,h,hpow⟩ := e
  let U := meet (C := C) p p'
  let r : Γ(U.toScheme,⊤) := ↑c
  have hH := native_linearHom_ambient_frame_transition_quotient A B (j₀ p p') (j₁ p p')
    (F.source p) (F.source p') (F.target p) (F.target p') a b h.source h.target
  rw [hpow] at hH
  exact ⟨U.topIso.hom r,hH,native_direct_subopen_frame_transition_as_ambient_sections
    D inf_le_left inf_le_right (F.model p) (F.model p') r h.model⟩

theorem agrees_on_rectangular_cover
    (mixed : ∀ a b k l, C (a,k) ⊓ C (b,l) ≤ C (a,l))
    (rows : ∀ a k l, EdgeMatches F (a,k) (a,l))
    (columns : ∀ a b l, EdgeMatches F (a,l) (b,l)) :
    SameNativeFrameTransitions (homFrames F) (modelFrames F) :=
  sameNativeFrameTransitions_of_rectangular_edges _ _ mixed
    (fun a k l => scalar_agrees F (rows a k l))
    (fun a b l => scalar_agrees F (columns a b l))

def glue (cover : (⨆ p, C p) = ⊤)
    (mixed : ∀ a b k l, C (a,k) ⊓ C (b,l) ≤ C (a,l))
    (rows : ∀ a k l, EdgeMatches F (a,k) (a,l))
    (columns : ∀ a b l, EdgeMatches F (a,l) (b,l)) :
    nativeLinearHomModuleSheaf A B ≅ D :=
  globalFrameIso (homFrames F) (modelFrames F) cover
    (agrees_on_rectangular_cover F mixed rows columns)

end EPI.NativeRectangularHomFrame
