import EPIPaperIActualOriginalFirstNormalHomogeneousIdealLine
import EPI.SeamFiberEquationLimit
import BiranIIOriginalTauFirstPositiveTwisting
import BiranIINativeSignedProjTensorIso
import EPIActualNativePullbackTensorCofinalIso
import EPIActualNativeFrameTransport
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Associator

/-! The very same original first strict sextic is a Cartier divisor
whose ideal module is inverse to the weighted line of class J=(6;2^10).
The plane twist carries the actual tau label none to 0. The inverse-image
ideal comparison uses the actual total transform, not flatness of the
blowup or the restriction to the sextic. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MvPolynomial
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open BiranII.OriginalTauFirstPlaneLabels BiranII.OriginalTauFirstPositiveTwisting
open EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
variable (K : Type u) [Field K]
private abbrev G := homogeneousSubmodule (Fin 3) K
private abbrev Gopt := homogeneousSubmodule (Option (Fin 2)) K

theorem actual_original_first_homogeneous_plane_ideal_cartier
    {d : ℕ} {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hne : F ≠ 0) :
    (Hypersurface.ideal hF).IsEffectiveCartier := by
  intro x
  have hcover : (⨆ i : Fin 3, Proj.basicOpen (G K) (X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (G K) X (irrelevant_eq_span_X (Fin 3) K).le
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hcover.ge (Opens.mem_top x))
  let j := inclusion K i
  let U : (space K 2).affineOpens :=
    ⟨j ''ᵁ ⊤,(isAffineOpen_top (SpecOf (MvPolynomial (Fin 2) K))).image_of_isOpenImmersion j⟩
  have hU : U.val = Proj.basicOpen (G K) (X i) :=
    j.image_top_eq_opensRange.trans (inclusion_range K i)
  obtain ⟨hI,ha⟩ := actual_original_first_homogeneous_chart_principal_regular K hF hne i
  exact ⟨U,hU.symm ▸ hi,_,ha,hI⟩

/-- This is the inverse of the *same* tau-first label isomorphism.
No alternative ordering of projective variables is used. -/
theorem actual_original_tau_first_inverse_positive_twisting (n : ℕ) :
    Nonempty ((pullback (tauFirstPlaneIso K).inv).obj
      (Proj.twistingSheaf (Gopt K) (n : ℤ)) ≅
      Proj.twistingSheaf (G K) (n : ℤ)) := by
  let T := Proj.twistingSheaf (G K) (n : ℤ)
  let e := tauFirstPlaneIso K
  obtain ⟨d,_⟩ := actual_original_tau_first_positive_twisting_rename K n
  exact ⟨(pullback e.inv).mapIso d.symm ≪≫
    (pullbackComp e.inv e.hom).app T ≪≫
    (pullbackCongr e.inv_hom_id).app T ≪≫
    (pullbackId _).app T⟩

variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {W : Ten → Fin 2 → PowerSeries K}

theorem actual_original_first_sextic_total_ideal_tensor
    [CharZero K] [IsAlgClosed K] (V : LocalDisk.Cover Y s)
    (d : Separated (specialList e)) (L : FiberEquation.Limit V W) :
    Nonempty ((pullback (down (specialList e))).obj
      (Proj.twistingSheaf (G K) (-6)) ≅
      siteTensor (ExceptionalWeight.weight (specialList e) (ordersOf EPI.Incidence.Coble.J)).sheaf
        (FiberEquation.center V).sheaf) := by
  let p := down (specialList e)
  let I := FiberEquation.sextic V
  let H := ExceptionalWeight.weight (specialList e) (ordersOf EPI.Incidence.Coble.J)
  let C := FiberEquation.center V
  have hI : I.IsEffectiveCartier :=
    actual_original_first_homogeneous_plane_ideal_cartier K V.sextic.degree V.sextic.nonzero
  have hC : C.IsEffectiveCartier := L.sextic
  have hH : H.IsEffectiveCartier := ExceptionalWeight.cartier d _
  have hProduct : I.comap p = H * C := FiberEquation.center_factor V d
  have hComap : (I.comap p).IsEffectiveCartier :=
    hProduct.symm ▸ TauCeti.isEffectiveCartier_mul hH hC
  obtain ⟨a,_⟩ := actual_original_first_homogeneous_ideal_is_negative_twist
    K V.sextic.degree V.sextic.nonzero
  let b : (pullback p).obj I.sheaf ≅ (I.comap p).sheaf :=
    @asIso _ _ _ _ _ (I.isIso_pullbackSheafHom p hI hComap)
  let c : (I.comap p).sheaf ≅ (H*C).sheaf :=
    eqToIso (congrArg (fun A : (central e).IdealSheafData => A.sheaf) hProduct)
  exact ⟨(pullback p).mapIso a ≪≫ b ≪≫ c ≪≫ (tensorProductSheafIso H hC).symm⟩

/-- The actual weighted line appearing in the native marked H¹
cokernel theorem, specialized to class J, tensors with the same
strict ideal line to give the native structure module. -/
theorem actual_original_first_sextic_weighted_tensor_inverse
    [CharZero K] [IsAlgClosed K] (V : LocalDisk.Cover Y s)
    (d : Separated (specialList e)) (L : FiberEquation.Limit V W) :
    let p := down (specialList e)
    let Q := (pullback (tauFirstPlaneIso K).inv).obj
      (Proj.twistingSheaf (Gopt K) (6 : ℤ))
    let H := ExceptionalWeight.weight (specialList e) (ordersOf EPI.Incidence.Coble.J)
    Nonempty (siteTensor (siteTensor ((pullback p).obj Q) H.sheaf)
      (FiberEquation.center V).sheaf ≅ O (central e)) := by
  intro p Q H
  let C := FiberEquation.center V
  let Tpos := Proj.twistingSheaf (G K) (6 : ℤ)
  let Tneg := Proj.twistingSheaf (G K) (-6)
  obtain ⟨a⟩ := actual_original_tau_first_inverse_positive_twisting K 6
  obtain ⟨b⟩ := actual_original_first_sextic_total_ideal_tensor K V d L
  let x : Fin 3 → MvPolynomial (Fin 3) K := MvPolynomial.X
  have hx (i : Fin 3) : x i ∈ G K 1 := X_mem_homogeneousSubmodule i
  have hcover : (⨆ i, Proj.basicOpen (G K) (x i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (G K) x (irrelevant_eq_span_X (Fin 3) K).le
  obtain ⟨c⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames p Tpos Tneg
    (proj_hasNativeCofinalFrames x hx hcover 6)
    (proj_hasNativeCofinalFrames x hx hcover (-6))
  let hZ : (6 : ℤ) + (-6) = 0 := by decide
  let z : siteTensor Tpos Tneg ≅ O (Plane K) :=
    Proj.twistingSheaf.nativeSignedProjTensorIso x hx hcover 6 (-6) ≪≫
      eqToIso (congrArg (Proj.twistingSheaf (G K)) hZ) ≪≫
      (Proj.unitIsoTwistingSheafZero (G K)).symm
  let eAssoc := TauCeti.SheafOfModules.tensorProductAssoc (central e).sheaf
    ((pullback p).obj Q) H.sheaf C.sheaf
  let eRight := TauCeti.SheafOfModules.tensorProductCongrRight (central e).sheaf
    (M := (pullback p).obj Q) b.symm
  let eLeft := TauCeti.SheafOfModules.tensorProductCongrLeft (central e).sheaf
    (N := (pullback p).obj Tneg) ((pullback p).mapIso a)
  exact ⟨eAssoc ≪≫ eRight ≪≫ eLeft ≪≫ c.symm ≪≫
    (pullback p).mapIso z ≪≫ EPI.ActualPullbackOpenFrame.pullbackUnitIso p⟩

end
end EPI.Incidence.Coble.FirstNormalNativeLine
