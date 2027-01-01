import EPIPaperISexticOriginalCobleWCanonicalSourceEdges
import EPIPaperISexticOriginalCobleWCanonicalTargetEdgeData
import EPIActualNativeLaurentDirectFrameEdges

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_Coble_W_canonical_direct_source_horizontal_edge (t : ℕ) (a b l : Ax.{u}) :
    let U := C K v p_z (a,l)
    let V := C K v p_z (b,l)
    let T := U ⊓ V
    let M := A K v t
    let y := originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down b.down l.down
    (nativeDirectSubopenFrame (show T ≤ V from inf_le_right) M
      (sourceFrame K v p_z t (b,l))).hom =
      (O T.toScheme).globalSectionsSmul (↑(y^(-(20*(t : ℤ)))) : Γ(T.toScheme,⊤)) ≫
      (nativeDirectSubopenFrame (show T ≤ U from inf_le_left) M
        (sourceFrame K v p_z t (a,l))).hom := by
  dsimp only
  let U := C K v p_z (a,l)
  let V := C K v p_z (b,l)
  let T := U ⊓ V
  let M := A K v t
  let h₀ : T ≤ U := inf_le_left
  let h₁ : T ≤ V := inf_le_right
  let y := originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down b.down l.down
  let r : Γ(T.toScheme,⊤) := ↑(y^(-((20*t : ℕ) : ℤ)))
  have hs := direct_native_frame_transition_of_over_site M h₀ h₁
    (sourceFrame K v p_z t (a,l)) (sourceFrame K v p_z t (b,l)) r
    (original_Coble_W_canonical_source_horizontal_edge K v p_z t a b l)
  have hr : r = (↑(y^(-(20*(t : ℤ)))) : Γ(T.toScheme,⊤)) := by
    dsimp [r]
  exact hs.trans (congrArg (fun c : Γ(T.toScheme,⊤) =>
    (O T.toScheme).globalSectionsSmul c ≫
      (nativeDirectSubopenFrame h₀ M (sourceFrame K v p_z t (a,l))).hom) hr)

theorem original_Coble_W_canonical_direct_source_vertical_edge (t : ℕ) (a k l : Ax.{u}) :
    let U := C K v p_z (a,k)
    let V := C K v p_z (a,l)
    let T := U ⊓ V
    let M := A K v t
    (nativeDirectSubopenFrame (show T ≤ V from inf_le_right) M
      (sourceFrame K v p_z t (a,l))).hom =
      (nativeDirectSubopenFrame (show T ≤ U from inf_le_left) M
        (sourceFrame K v p_z t (a,k))).hom := by
  dsimp only
  let U := C K v p_z (a,k)
  let V := C K v p_z (a,l)
  let T := U ⊓ V
  let M := A K v t
  let h₀ : T ≤ U := inf_le_left
  let h₁ : T ≤ V := inf_le_right
  have hs := direct_native_frame_transition_of_over_site M h₀ h₁
    (sourceFrame K v p_z t (a,k)) (sourceFrame K v p_z t (a,l)) (1 : Γ(T.toScheme,⊤))
    (original_Coble_W_canonical_source_vertical_edge K v p_z t a k l)
  rw [globalSectionsSmul_one, Category.id_comp] at hs
  exact hs

theorem original_Coble_W_canonical_direct_target_horizontal_edge (d : ℕ)
    (b : TargetFrames K v p_z d) (hb : OriginalCobleWCanonicalEulerTargetTransitions b)
    (i j l : Ax.{u}) :
    let U := C K v p_z (i,l)
    let V := C K v p_z (j,l)
    let T := U ⊓ V
    let M := B K v d
    let y := originalCobleWNamedBidegreeModelHorizontalUnit K v p_z i.down j.down l.down
    (nativeDirectSubopenFrame (show T ≤ V from inf_le_right) M (b (j,l))).hom =
      (O T.toScheme).globalSectionsSmul
        ((↑(y^(2*((d/6 : ℕ) : ℤ))) : Γ(T.toScheme,⊤)) *
          ((↑(y^(-(40*((d/6 : ℕ) : ℤ)))) : Γ(T.toScheme,⊤)) *
           (↑(y^(6*(d : ℤ))) : Γ(T.toScheme,⊤)))) ≫
      (nativeDirectSubopenFrame (show T ≤ U from inf_le_left) M (b (i,l))).hom := by
  dsimp only
  let U := C K v p_z (i,l)
  let V := C K v p_z (j,l)
  let T := U ⊓ V
  let M := B K v d
  let h₀ : T ≤ U := inf_le_left
  let h₁ : T ≤ V := inf_le_right
  let y := originalCobleWNamedBidegreeModelHorizontalUnit K v p_z i.down j.down l.down
  let r : Γ(T.toScheme,⊤) := ↑(y^(6*(d : ℤ)-38*((d/6 : ℕ) : ℤ)))
  have hs := direct_native_frame_transition_of_over_site M h₀ h₁ (b (i,l)) (b (j,l)) r
    (hb.horizontal i j l)
  exact hs.trans (congrArg (fun c : Γ(T.toScheme,⊤) =>
    (O T.toScheme).globalSectionsSmul c ≫ (nativeDirectSubopenFrame h₀ M (b (i,l))).hom)
    (target_horizontal_power_readback y d (d/6)))

theorem original_Coble_W_canonical_direct_target_vertical_edge (d : ℕ)
    (b : TargetFrames K v p_z d) (hb : OriginalCobleWCanonicalEulerTargetTransitions b)
    (a k l : Ax.{u}) :
    let U := C K v p_z (a,k)
    let V := C K v p_z (a,l)
    let T := U ⊓ V
    let M := B K v d
    let z := originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down k.down l.down
    (nativeDirectSubopenFrame (show T ≤ V from inf_le_right) M (b (a,l))).hom =
      (O T.toScheme).globalSectionsSmul (↑(z^(d/6)) : Γ(T.toScheme,⊤)) ≫
      (nativeDirectSubopenFrame (show T ≤ U from inf_le_left) M (b (a,k))).hom := by
  dsimp only
  let U := C K v p_z (a,k)
  let V := C K v p_z (a,l)
  let T := U ⊓ V
  let M := B K v d
  let h₀ : T ≤ U := inf_le_left
  let h₁ : T ≤ V := inf_le_right
  let z := originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down k.down l.down
  exact direct_native_frame_transition_of_over_site M h₀ h₁ (b (a,k)) (b (a,l))
    (↑(z^(d/6)) : Γ(T.toScheme,⊤)) (hb.vertical a k l)

end EPIPaperISexticProj.E0AlgebraicSpecialization
