import EPIActualNativeRectangularHomFrame
import EPIPaperISexticOriginalCobleWNamedBidegreeCellFrames
import EPIPaperISexticOriginalCobleDVRSecondWNativeSourceSignedFrames

/-! Realize the native rectangular frame data on the original W:
same two pulled extending modules, canonical original Euler cells,
and the genuine named signed tensor. No restriction-transition
calculation is repeated in this provider. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules TopologicalSpace
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPIPaperISexticProj.E0AlgebraicSpecialization.OriginalWNativeHomGeometry
open EPIPaperISexticProj
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
abbrev Ax := ULift.{u} (Fin 2)
abbrev Cell := Ax.{u} × Ax.{u}
abbrev A (t : ℕ) :=
  (pullback (originalCobleDVRSecondGlobalWToCentral K v)).obj
    ((pullback (originalCobleDVRSecondCentralToGlobal K v)).obj
      (originalCobleDVRSecondExtendingSource K v t))
abbrev B (d : ℕ) :=
  (pullback (originalCobleDVRSecondGlobalWToCentral K v)).obj
    ((pullback (originalCobleDVRSecondCentralToGlobal K v)).obj
      (originalCobleDVRSecondExtendingTarget K v d (d/6)))

variable (p_z : W K v ⟶ Proj (grade K))
abbrev C (p : Cell.{u}) : (W K v).Opens :=
  originalCobleDVRSecondWActualEulerCell K v p_z p.1.down p.2.down
abbrev D (d t : ℕ) :=
  originalCobleWNamedBidegreeLine K v p_z (originalCobleWNativeExtendingHomDegree d t) (d/6)

def sourceFrame (t : ℕ) (p : Cell.{u}) : FrameAt (A K v t) (C K v p_z p) := by
  let p_y := originalCobleDVRSecondWToBinaryGamma K v
  let U := Proj.basicOpen (grade K) (MvPolynomial.X p.1.down)
  let h : C K v p_z p ≤ p_y ⁻¹ᵁ U := inf_le_left
  exact restrictNativeFrame (A K v t) (homOfLE h)
    (originalCobleDVRSecondWNativeSignedSourceFrame K v t p.1.down U le_rfl)

abbrev TargetFrames (d : ℕ) := ∀ p : Cell.{u}, FrameAt (B K v d) (C K v p_z p)

def frames (d t : ℕ) (b : TargetFrames K v p_z d) :
    Frames (C K v p_z) (A K v t) (B K v d) (D K v p_z d t) where
  source := sourceFrame K v p_z t
  target := b
  model p := originalCobleWNamedBidegreeCellFrame K v p_z
    (originalCobleWNativeExtendingHomDegree d t) (d/6) p.1.down p.2.down

theorem lift_cover : (⨆ p : Cell.{u}, C K v p_z p) = ⊤ := by
  apply top_unique
  intro x hx
  obtain ⟨p,hp⟩ := Opens.mem_iSup.mp
    ((originalCobleDVRSecondWActualEulerCells_cover K v p_z).ge hx)
  exact Opens.mem_iSup.mpr ⟨(⟨p.1⟩,⟨p.2⟩),hp⟩

theorem mixed (a b k l : Ax.{u}) : C K v p_z (a,k) ⊓ C K v p_z (b,l) ≤ C K v p_z (a,l) :=
  originalCobleDVRSecondWActualEulerCells_mixed_edge K v p_z a.down k.down b.down l.down

end EPIPaperISexticProj.E0AlgebraicSpecialization.OriginalWNativeHomGeometry
