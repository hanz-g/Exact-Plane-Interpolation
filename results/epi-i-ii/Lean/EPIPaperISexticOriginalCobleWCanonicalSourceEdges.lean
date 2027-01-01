import EPIPaperISexticOriginalCobleWCanonicalSourceCommonValue
import EPIPaperISexticOriginalCobleWNamedBidegreeModelOverlap

/-! The two actual canonical source edge scalars are forced by the
original signed old-J pullback. They are the same projected horizontal
ratio used by the model, and one on the vertical edge. No actual target
scalar or existence of p_z is proved here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativeFrameCoefficient EPI.ActualOpenDualFrame
open EPI.ActualNativeLaurentChartReadback EPI.ActualNativePullbackSections
open EPI.ActualSignedProjPulledFrames EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev p_y := originalCobleDVRSecondWToBinaryGamma K v
private abbrev n (t : ℕ) : ℤ := -((20*t : ℕ) : ℤ)
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev atm (t : ℕ) (p : Cell.{u}) :=
  ambientCompatibleFrameSection (A K v t) (C K v p_z p) (sourceFrame K v p_z t p)
private theorem yOpening (p : Cell.{u}) : C K v p_z p ≤ (p_y K v) ⁻¹ᵁ Xo K p.1.down := inf_le_left

private theorem hom_of_ambient_frame_restriction {X : Scheme.{u}} (M : X.Modules)
    {T U : X.Opens} (h : T ≤ U) (e : O U.toScheme ≅ M.restrict U.ι) :
    (restrictNativeFrame M (homOfLE h) e).hom =
      frameHom M T (M.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection M U e)) := by
  let q := restrictNativeFrame M (homOfLE h) e
  have hs : ambientCompatibleFrameSection M T q =
      M.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection M U e) :=
    (congrArg (ambientCompatibleFrameSection M T)
      (over_site_and_direct_native_subopen_frame_eq h M e)).trans
        (native_direct_subopen_frame_ambient_section M h e)
  exact (ambientCompatibleFrameSection_hom M T q).symm.trans (congrArg (frameHom M T) hs)

private theorem actual_source_edge_from_ambient (t : ℕ) (p p' : Cell.{u}) (T : (W K v).Opens)
    (h₀ : T ≤ C K v p_z p) (h₁ : T ≤ C K v p_z p') (a : Γ(W K v,T))
    (h : (A K v t).presheaf.map (homOfLE h₁).op (atm K v p_z t p') =
      a • (A K v t).presheaf.map (homOfLE h₀).op (atm K v p_z t p)) :
    (restrictNativeFrame (A K v t) (homOfLE h₁) (sourceFrame K v p_z t p')).hom =
      (O T.toScheme).globalSectionsSmul (T.topIso.inv a) ≫
        (restrictNativeFrame (A K v t) (homOfLE h₀) (sourceFrame K v p_z t p)).hom := by
  let M := A K v t
  let s := M.presheaf.map (homOfLE h₀).op (atm K v p_z t p)
  have h₁' := hom_of_ambient_frame_restriction M h₁ (sourceFrame K v p_z t p')
  have h₀' := hom_of_ambient_frame_restriction M h₀ (sourceFrame K v p_z t p)
  exact h₁'.trans ((congrArg (frameHom M T) h).trans
    ((frameHom_scalar_coefficient M T s a).trans
      (congrArg ((O T.toScheme).globalSectionsSmul (T.topIso.inv a) ≫ ·) h₀'.symm)))

set_option maxRecDepth 1600 in
theorem original_Coble_W_canonical_source_vertical_edge (t : ℕ) (a k l : Ax.{u}) :
    let T := C K v p_z (a,k) ⊓ C K v p_z (a,l)
    let M := A K v t
    (restrictNativeFrame M (homOfLE (show T ≤ C K v p_z (a,l) from inf_le_right))
      (sourceFrame K v p_z t (a,l))).hom =
    (O T.toScheme).globalSectionsSmul (1 : Γ(T.toScheme,⊤)) ≫
      (restrictNativeFrame M (homOfLE (show T ≤ C K v p_z (a,k) from inf_le_left))
      (sourceFrame K v p_z t (a,k))).hom := by
  let T := C K v p_z (a,k) ⊓ C K v p_z (a,l)
  let M := A K v t
  let h₀ : T ≤ C K v p_z (a,k) := inf_le_left
  let h₁ : T ≤ C K v p_z (a,l) := inf_le_right
  have h0 := original_Coble_W_canonical_source_section_restrict_to_true_common_open K v p_z t (a,k) T h₀
  have h1 := original_Coble_W_canonical_source_section_restrict_to_true_common_open K v p_z t (a,l) T h₁
  have hd : M.presheaf.map (homOfLE h₁).op (atm K v p_z t (a,l)) =
      (1 : Γ(W K v,T)) • M.presheaf.map (homOfLE h₀).op (atm K v p_z t (a,k)) :=
    (h1.trans h0.symm).trans (one_smul _ _).symm
  have hs := actual_source_edge_from_ambient K v p_z t (a,k) (a,l) T h₀ h₁ 1 hd
  exact hs.trans (congrArg (fun r : Γ(T.toScheme,⊤) => (O T.toScheme).globalSectionsSmul r ≫
    (restrictNativeFrame M (homOfLE h₀) (sourceFrame K v p_z t (a,k))).hom) (map_one T.topIso.inv.hom))

set_option maxRecDepth 1600 in
theorem original_Coble_W_canonical_source_horizontal_edge (t : ℕ) (a b l : Ax.{u}) :
    let T := C K v p_z (a,l) ⊓ C K v p_z (b,l)
    let M := A K v t
    (restrictNativeFrame M (homOfLE (show T ≤ C K v p_z (b,l) from inf_le_right))
      (sourceFrame K v p_z t (b,l))).hom =
    (O T.toScheme).globalSectionsSmul
      (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down b.down l.down ^ n t) : Γ(T.toScheme,⊤)) ≫
      (restrictNativeFrame M (homOfLE (show T ≤ C K v p_z (a,l) from inf_le_left))
      (sourceFrame K v p_z t (a,l))).hom := by
  let T := C K v p_z (a,l) ⊓ C K v p_z (b,l)
  let M := A K v t
  let Q : (Proj (grade K)).Modules := Proj.twistingSheaf (grade K) (n t)
  let f := p_y K v
  let U := Xo K a.down ⊓ Xo K b.down
  let i := originalCobleDVRSecondWBinaryLiteralDegreeOne K a.down
  let j := originalCobleDVRSecondWBinaryLiteralDegreeOne K b.down
  let h₀ : T ≤ C K v p_z (a,l) := inf_le_left
  let h₁ : T ≤ C K v p_z (b,l) := inf_le_right
  let H : T ≤ f ⁻¹ᵁ U := by
    rw [Scheme.Hom.preimage_inf]
    exact le_inf (h₀.trans (yOpening K v p_z (a,l))) (h₁.trans (yOpening K v p_z (b,l)))
  let r := nativeProjectedSignedRatioUnit (grade K) f i j U inf_le_left inf_le_right T H
  let c : Γ(W K v,T) := ↑(r^(n t))
  let e := originalCobleDVRSecondWNativeSourceSignedIso K v t
  let φ := (f.appLE U T H).hom.toMonoidHom
  let u := signedOrderedRatioUnit (grade K) i j U inf_le_left inf_le_right
  have hc : f.appLE U T H (↑(u^(n t)) : Γ(Proj (grade K),U)) = c :=
    congrArg (fun s : (Γ(W K v,T))ˣ => (↑s : Γ(W K v,T))) (map_zpow (Units.map φ) u (n t))
  have h0 := original_Coble_W_canonical_source_section_restrict_to_true_common_open K v p_z t (a,l) T h₀
  have h1 := original_Coble_W_canonical_source_section_restrict_to_true_common_open K v p_z t (b,l) T h₁
  let s : Γ((pullback f).obj Q,T) := actualNativePullSectionLE f Q (Xo K a.down) T
    (h₀.trans (yOpening K v p_z (a,l)))
    (Proj.twistingSheaf.epiThinChartGenerator (n t) (MvPolynomial.X a.down) i (Xo K a.down) le_rfl)
  have hr := (actual_native_pull_signed_Proj_generator_LE_ratio (grade K) f (n t)
    i j U inf_le_left inf_le_right T H).trans (congrArg (fun z : Γ(W K v,T) => z • s) hc)
  have hd : M.presheaf.map (homOfLE h₁).op (atm K v p_z t (b,l)) =
      c • M.presheaf.map (homOfLE h₀).op (atm K v p_z t (a,l)) :=
    h1.trans ((congrArg (e.inv.app T).hom hr).trans
      ((Scheme.Modules.Hom.app_smul e.inv c s).trans (congrArg (c • ·) h0.symm)))
  have hc' : T.topIso.inv c =
      (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down b.down l.down ^ n t) : Γ(T.toScheme,⊤)) :=
    congrArg (fun u' : (Γ(T.toScheme,⊤))ˣ => (↑u' : Γ(T.toScheme,⊤)))
      (map_zpow (Units.map T.topIso.inv.hom.toMonoidHom) r (n t))
  exact (actual_source_edge_from_ambient K v p_z t (a,l) (b,l) T h₀ h₁ c hd).trans
    (congrArg (fun z : Γ(T.toScheme,⊤) => (O T.toScheme).globalSectionsSmul z ≫
      (restrictNativeFrame M (homOfLE h₀) (sourceFrame K v p_z t (a,l))).hom) hc')

end EPIPaperISexticProj.E0AlgebraicSpecialization
