import EPIPaperISexticOriginalCobleWNamedBidegreeLine
import EPIPaperISexticOriginalCobleDVRSecondWActualEulerCellCover
import EPIPaperISexticOriginalCobleDVRSecondWNativeSourceSignedFrames
import EPIActualNativeLinearHomFrameOverlapQuotient
import EPIActualNativeDirectSubopenFrameTransition
import EPISchemeNativeCoverRectangularFrameTransitions
import EPISchemeNativeCoverFrameCocycleIso

/-! Paper I §13.3: the actual native extending Hom on the original W
is the literal named O_W(h,q), conditional on the original Euler fibre
projection and the specified original native cell-frame readbacks.
The four cell opens/cover are canonical from the same projections. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativeLaurentChartReadback EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
private abbrev Ax := ULift.{u} (Fin 2)
private abbrev Cell := Ax.{u} × Ax.{u}
private abbrev A (t : ℕ) :=
  (pullback (originalCobleDVRSecondGlobalWToCentral K v)).obj
    ((pullback (originalCobleDVRSecondCentralToGlobal K v)).obj
      (originalCobleDVRSecondExtendingSource K v t))
private abbrev B (d : ℕ) :=
  (pullback (originalCobleDVRSecondGlobalWToCentral K v)).obj
    ((pullback (originalCobleDVRSecondCentralToGlobal K v)).obj
      (originalCobleDVRSecondExtendingTarget K v d (d/6)))

variable (p_z : W K v ⟶ Proj (grade K))
private abbrev C (p : Cell.{u}) : (W K v).Opens :=
  originalCobleDVRSecondWActualEulerCell K v p_z p.1.down p.2.down
private abbrev E (p p' : Cell.{u}) := C K v p_z p ⊓ C K v p_z p'
private abbrev j₀ (p p' : Cell.{u}) : E K v p_z p p' ⟶ C K v p_z p := homOfLE inf_le_left
private abbrev j₁ (p p' : Cell.{u}) : E K v p_z p p' ⟶ C K v p_z p' := homOfLE inf_le_right
private abbrev R (p p' : Cell.{u}) := Γ((E K v p_z p p').toScheme,⊤)
private abbrev D (d t : ℕ) := originalCobleWNamedBidegreeLine K v p_z
  (originalCobleWNativeExtendingHomDegree d t) (d/6)

/-- Same original signed source frame, on an actual Euler cell. -/
def originalCobleWEulerNativeSourceFrame (t : ℕ) (p : Cell.{u}) :
    O (C K v p_z p).toScheme ≅ (A K v t).restrict (C K v p_z p).ι :=
  let D₀ := Proj.basicOpen (grade K) (MvPolynomial.X p.1.down)
  let h : C K v p_z p ≤ originalCobleDVRSecondWToBinaryGamma K v ⁻¹ᵁ D₀ := inf_le_left
  restrictNativeFrame (A K v t) (homOfLE h)
    (originalCobleDVRSecondWNativeSignedSourceFrame K v t p.1.down D₀ le_rfl)

section Edges

variable {K v p_z} {d t : ℕ}
private abbrev TF :=
  ∀ p : Cell.{u}, O (C K v p_z p).toScheme ≅ (B K v d).restrict (C K v p_z p).ι
private abbrev DF :=
  ∀ p : Cell.{u}, O (C K v p_z p).toScheme ≅ (D K v p_z d t).restrict (C K v p_z p).ι

/-- Same actual Euler intersection, with true site source/target
restricted frames and the true direct frame of the named tensor. -/
structure OriginalCobleWEulerHomFrameEdge
    (b : TF (K := K) (v := v) (p_z := p_z) (d := d))
    (e : DF (K := K) (v := v) (p_z := p_z) (d := d) (t := t))
    (p p' : Cell.{u}) (u w z : (R K v p_z p p')ˣ) where
  source : (restrictNativeFrame (A K v t) (j₁ K v p_z p p')
      (originalCobleWEulerNativeSourceFrame K v p_z t p')).hom =
    (O (E K v p_z p p').toScheme).globalSectionsSmul (↑u : R K v p_z p p') ≫
      (restrictNativeFrame (A K v t) (j₀ K v p_z p p')
        (originalCobleWEulerNativeSourceFrame K v p_z t p)).hom
  target : (restrictNativeFrame (B K v d) (j₁ K v p_z p p') (b p')).hom =
    (O (E K v p_z p p').toScheme).globalSectionsSmul (↑w : R K v p_z p p') ≫
      (restrictNativeFrame (B K v d) (j₀ K v p_z p p') (b p)).hom
  model : (nativeDirectSubopenFrame (show E K v p_z p p' ≤ C K v p_z p' from inf_le_right)
      (D K v p_z d t) (e p')).hom =
    (O (E K v p_z p p').toScheme).globalSectionsSmul (↑z : R K v p_z p p') ≫
      (nativeDirectSubopenFrame (show E K v p_z p p' ≤ C K v p_z p from inf_le_left)
        (D K v p_z d t) (e p)).hom

structure OriginalCobleWEulerHomFrameData
    (b : TF (K := K) (v := v) (p_z := p_z) (d := d))
    (e : DF (K := K) (v := v) (p_z := p_z) (d := d) (t := t)) where
  fibre : ∀ (a k l : Ax.{u}), (R K v p_z (a,k) (a,l))ˣ
  base : ∀ (a b' l : Ax.{u}), (R K v p_z (a,l) (b',l))ˣ
  vertical : ∀ (a k l : Ax.{u}), OriginalCobleWEulerHomFrameEdge b e (a,k) (a,l) 1
    ((fibre a k l)^(d/6)) ((fibre a k l)^(d/6))
  horizontal : ∀ (a b' l : Ax.{u}), OriginalCobleWEulerHomFrameEdge b e (a,l) (b',l)
    ((base a b' l)^(-((20*t : ℕ) : ℤ)))
    ((base a b' l)^(6*(d : ℤ)-38*((d/6 : ℕ) : ℤ)))
    ((base a b' l)^(originalCobleWNativeExtendingHomDegree d t))

def originalCobleWEulerHomFrames
    (b : TF (K := K) (v := v) (p_z := p_z) (d := d)) :
    NativeCoverFrames (C K v p_z) (nativeLinearHomModuleSheaf (A K v t) (B K v d)) where
  frame p := nativeLinearHomFrameSection _ _ (C K v p_z p)
    (originalCobleWEulerNativeSourceFrame K v p_z t p) (b p)
  basis p := native_linearHom_frame_section_is_basis _ _ (C K v p_z p)
    (originalCobleWEulerNativeSourceFrame K v p_z t p) (b p)

def originalCobleWEulerBidegreeModelFrames
    (e : DF (K := K) (v := v) (p_z := p_z) (d := d) (t := t)) :
    NativeCoverFrames (C K v p_z) (D K v p_z d t) where
  frame p := ambientCompatibleFrameSection _ _ (e p)
  basis p := ambientCompatibleFrameSection_bijective _ _ (e p)

private theorem edge_match
    {b : TF (K := K) (v := v) (p_z := p_z) (d := d)}
    {e : DF (K := K) (v := v) (p_z := p_z) (d := d) (t := t)}
    {p p' : Cell.{u}} {u w z : (R K v p_z p p')ˣ}
    (H : OriginalCobleWEulerHomFrameEdge b e p p' u w z) (hpow : u⁻¹*w = z) :
    ∃ r : Γ(W K v,E K v p_z p p'),
      (originalCobleWEulerHomFrames (t := t) b).on p' (E K v p_z p p') inf_le_right =
        r • (originalCobleWEulerHomFrames (t := t) b).on p (E K v p_z p p') inf_le_left ∧
      (originalCobleWEulerBidegreeModelFrames e).on p' (E K v p_z p p') inf_le_right =
        r • (originalCobleWEulerBidegreeModelFrames e).on p (E K v p_z p p') inf_le_left := by
  let T := E K v p_z p p'
  let r : Γ(T.toScheme,⊤) := ↑z
  have hH := native_linearHom_ambient_frame_transition_quotient (A K v t) (B K v d)
    (j₀ K v p_z p p') (j₁ K v p_z p p')
    (originalCobleWEulerNativeSourceFrame K v p_z t p)
    (originalCobleWEulerNativeSourceFrame K v p_z t p') (b p) (b p') u w H.source H.target
  rw [hpow] at hH
  exact ⟨T.topIso.hom r,hH,native_direct_subopen_frame_transition_as_ambient_sections
    (D K v p_z d t) inf_le_left inf_le_right (e p) (e p') r H.model⟩

private theorem exact_horizontal_Hom_unit {S : Type u} [CommRing S] (y : Sˣ) (d t : ℕ) :
    (y^(-((20*t : ℕ) : ℤ)))⁻¹ * y^(6*(d : ℤ)-38*((d/6 : ℕ) : ℤ)) =
      y^(originalCobleWNativeExtendingHomDegree d t) := by
  rw [← zpow_neg, ← zpow_add]
  apply congrArg (fun n : ℤ => y^n)
  push_cast
  dsimp [originalCobleWNativeExtendingHomDegree]
  ring

private theorem actual_euler_cells_cover_lifted :
    (⨆ p : Cell.{u}, C K v p_z p) = ⊤ := by
  apply top_unique
  intro x hx
  obtain ⟨p,hp⟩ := Opens.mem_iSup.mp
    ((originalCobleDVRSecondWActualEulerCells_cover K v p_z).ge hx)
  exact Opens.mem_iSup.mpr ⟨(⟨p.1⟩,⟨p.2⟩),hp⟩

theorem original_Coble_W_native_Hom_bidegree_cocycle
    (b : TF (K := K) (v := v) (p_z := p_z) (d := d))
    (e : DF (K := K) (v := v) (p_z := p_z) (d := d) (t := t))
    (H : OriginalCobleWEulerHomFrameData b e) :
    SameNativeFrameTransitions (originalCobleWEulerHomFrames (t := t) b)
      (originalCobleWEulerBidegreeModelFrames e) := by
  refine sameNativeFrameTransitions_of_rectangular_edges _ _ ?_ ?_ ?_
  · intro a b' k l
    exact originalCobleDVRSecondWActualEulerCells_mixed_edge K v p_z a.down k.down b'.down l.down
  · intro a k l
    exact edge_match (H.vertical a k l) (by rw [inv_one,one_mul])
  · intro a b' l
    exact edge_match (H.horizontal a b' l) (exact_horizontal_Hom_unit (H.base a b' l) d t)

/-- The actual native linear-Hom sheaf between the two original
extending modules restricted to W is the named native O_W(h,q).
The genuine Euler p_z and the exact cell frames/readbacks are inputs. -/
def originalCobleWNativeHomIsoNamedBidegree
    (b : TF (K := K) (v := v) (p_z := p_z) (d := d))
    (e : DF (K := K) (v := v) (p_z := p_z) (d := d) (t := t))
    (H : OriginalCobleWEulerHomFrameData b e) :
    nativeLinearHomModuleSheaf (A K v t) (B K v d) ≅ D K v p_z d t :=
  globalFrameIso (originalCobleWEulerHomFrames (t := t) b)
    (originalCobleWEulerBidegreeModelFrames e) actual_euler_cells_cover_lifted
    (original_Coble_W_native_Hom_bidegree_cocycle b e H)

end Edges
end EPIPaperISexticProj.E0AlgebraicSpecialization
