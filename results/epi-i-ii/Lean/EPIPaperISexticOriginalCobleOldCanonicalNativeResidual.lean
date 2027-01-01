import EPIPaperISexticOriginalCobleOldReesGammaACoefficient
import EPIPaperISexticOriginalCobleDVRReesAwayCut

/-! The actual original old conductor affine chart, expressed in its
true Rees ring before applying its native ΓSpec isomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev B (s : actualReesIndex (J K)) := actualReesChart (J K) s
private abbrev β (s : actualReesIndex (J K)) : Poly₂ K →+* B K s :=
  originalCobleOldReesAwayCoeff K (actualReesMonomial (J K) s)

theorem originalCobleOldCanonicalNativeResidual
    (s : actualReesIndex (J K)) (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val))) :
    ∃ g₀ : B K s, Function.Injective (fun x : B K s => g₀*x) ∧
      RingHom.ker (originalCobleConductorReesChartRingHom K s hn hp) = Ideal.span (Set.singleton g₀) ∧
      β K s (literalOriginalY0Equation K) = (β K s s.val)^2*g₀ := by
  let R := CommRingCat.of (B K s)
  let e := Scheme.ΓSpecIso R
  let C := Γ(Spec R,⊤)
  let φ := originalCobleConductorReesChartRingHom K s hn hp
  let I := originalCobleOldReesGammaIdealOnChart K s
  let ι : C →+* B K s := e.hom.hom
  have hι := ConcreteCategory.bijective_of_isIso e.hom
  obtain ⟨g,hreg,hΓ,hF⟩ := originalCobleOldRees_true_residual_regular_frame K s
  have hI : I = (RingHom.ker φ).comap ι :=
    (originalCobleOldReesGammaCoeff_ker K s hn hp).trans (RingHom.comap_ker φ ι)
  have hΓ' : RingHom.ker φ = Ideal.span (Set.singleton (ι g)) := by
    have hK : (I.map ι) = RingHom.ker φ :=
      (congrArg (fun L : Ideal C => L.map ι) hI).trans
        (Ideal.map_comap_of_surjective ι hι.surjective _)
    have hs : ι '' (Set.singleton g) = Set.singleton (ι g) := Set.image_singleton
    exact hK.symm.trans ((congrArg (fun L : Ideal C => L.map ι) hΓ).trans
      ((Ideal.map_span ι (Set.singleton g)).trans (congrArg Ideal.span hs)))
  have hU : ι (originalCobleOldNativeFrameRadius K s) = β K s s.val :=
    e.inv_hom_id_apply _
  have hhF : ι (originalCobleOldNativeFrameTotal K s) = β K s (literalOriginalY0Equation K) :=
    (e.inv_hom_id_apply _).trans (originalCobleOldReesSexticPullback_eq_polynomial K s)
  refine ⟨ι g, ?_, hΓ', ?_⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := hι.surjective x
    obtain ⟨b,rfl⟩ := hι.surjective y
    have hh : ι (g*a) = ι (g*b) :=
      (map_mul ι _ _).trans (h.trans (map_mul ι _ _).symm)
    exact congrArg ι (hreg.left (hι.injective hh))
  calc
    _ = ι (originalCobleOldNativeFrameTotal K s) := hhF.symm
    _ = ι ((originalCobleOldNativeFrameRadius K s)^2*g) := congrArg ι hF
    _ = ((ι (originalCobleOldNativeFrameRadius K s))^2) * ι g :=
      (map_mul ι _ _).trans
        (congrArg (fun x : B K s => x * ι g) (map_pow ι _ 2))
    _ = _ := congrArg (fun x : B K s => x^2 * ι g) hU

end EPIPaperISexticProj.E0AlgebraicSpecialization
