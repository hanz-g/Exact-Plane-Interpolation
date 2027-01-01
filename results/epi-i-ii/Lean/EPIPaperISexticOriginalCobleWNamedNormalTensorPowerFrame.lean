import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerFrameArrow
import EPIPaperISexticOriginalCobleWNamedNormalTensorPowerPredegreeValue

/-! Frame value in O(2n,n) on the chosen W, obtained by composing the predegree and degree identities. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualNativeRegularIdealTensorPower
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W₀ := W K (v K)
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev L := originalActualEulerSeamPositiveLine K
private abbrev Q (n : ℕ) := originalCobleWNamedBidegreeLine K (v K) (pz K) (2*(n:ℤ)) n
private abbrev nf (a : ℤ) (b : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K (v K) (pz K) a b

private abbrev Rn (n : ℕ) := originalCobleWNamedBidegreeLine K (v K) (pz K) ((n:ℤ)*2) (n*1)
set_option maxRecDepth 1600 in
theorem original_Coble_W_named_normal_tensor_power_frame_value
    (n : ℕ) (p : Cell.{u}) (T : (W₀ K).Opens) (hT : T≤C K (v K) (pz K) p) :
    Scheme.Modules.Hom.app (X := W₀ K) (originalActualWNamedNormalTensorPowerFrameIso K n).hom T
      (nativeSiteTensorPowerPureSection (L K) T ((nf K 2 1).on p T hT) n) =
      (nf K (2*(n:ℤ)) n).on p T hT := by
  let A : (W₀ K).Modules := nativeSiteTensorPower (W₀ K) (L K) n
  let B : (W₀ K).Modules := Q K n
  let b : A ≅ Rn K n := originalCobleWNamedBidegreeTensorPowerFrameIso K (v K) (pz K) 2 1 n
  let d : Rn K n ≅ B := originalActualWNamedNormalTensorPowerDegreeTransport K n
  let s : Γ(A,T) := nativeSiteTensorPowerPureSection (L K) T ((nf K 2 1).on p T hT) n
  let t : Γ(Rn K n,T) := (nf K ((n:ℤ)*2) (n*1)).on p T hT
  let u : Γ(B,T) := (nf K (2*(n:ℤ)) n).on p T hT
  have hArrow : ((originalActualWNamedNormalTensorPowerFrameIso K n).hom : A ⟶ B) = ((b ≪≫ d).hom : A ⟶ B) :=
    original_Coble_W_named_normal_tensor_power_frame_arrow K n
  have hb : b.hom.app T s = t := original_Coble_W_named_normal_tensor_power_predegree_frame_value K n p T hT
  have hd : d.hom.app T t = u := original_Coble_W_named_normal_tensor_power_degree_transport_frame_value K n p T hT
  have hComp : Scheme.Modules.Hom.app (X := W₀ K) ((b ≪≫ d).hom : A ⟶ B) T s =
      d.hom.app T (b.hom.app T s) :=
    ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app (U := T) b.hom d.hom) s
  exact (congrArg (fun f : A ⟶ B => Scheme.Modules.Hom.app (X := W₀ K) f T s) hArrow).trans
    (hComp.trans ((congrArg (d.hom.app T).hom hb).trans hd))


end EPIPaperISexticProj.E0AlgebraicSpecialization
