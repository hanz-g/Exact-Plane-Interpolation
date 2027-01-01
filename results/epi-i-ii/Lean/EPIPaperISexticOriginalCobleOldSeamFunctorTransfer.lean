import EPIPaperISexticOriginalCobleOldGammaBoundary

/-! Closed-seam transfer for native morphisms, using the actual pullback
comparisons for one commuting scheme square. This is not a construction
of the central scheme or of the fibrewise line bundle identifications. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits (comp_zero zero_comp)
open AlgebraicGeometry.Scheme.Modules
open EPIPaperISexticProj
open scoped AlgebraicGeometry

namespace EPI.ActualClosedBoundary
universe u

/-- Pullback-zero on the right gives pullback-zero on their common
seam, in the true iterated pullback coming from the left. -/
theorem iterated_pullback_zero_of_commuting_seam
    {Z X W T : Scheme.{u}} (iX : X ⟶ Z) (iW : W ⟶ Z)
    (sX : T ⟶ X) (sW : T ⟶ W) (h : sX ≫ iX = sW ≫ iW)
    {A B : Z.Modules} (a : A ⟶ B) (hw : (pullback iW).map a = 0) :
    (pullback sX).map ((pullback iX).map a) = 0 := by
  let F := pullback iW ⋙ pullback sW
  let G := pullback iX ⋙ pullback sX
  let e : F ≅ G :=
    pullbackComp sW iW ≪≫ pullbackCongr h.symm ≪≫ (pullbackComp sX iX).symm
  have hz : F.map a = 0 := by
    change (pullback sW).map ((pullback iW).map a) = 0
    rw [hw, Functor.map_zero]
  change G.map a = 0
  let _ : IsIso (e.inv.app B) := Iso.isIso_hom (e.symm.app B)
  apply (cancel_mono (e.inv.app B)).1
  simpa only [hz, comp_zero, zero_comp] using e.inv.naturality a

end EPI.ActualClosedBoundary

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.ActualClosedBoundary
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev I := originalCobleStrictTransformIdeal K
private abbrev A₀ (t : ℕ) : (Y K).Modules := ((originalCobleOldExceptionalIdeal K)^t).sheaf
private abbrev B₀ (d : ℕ) : (Y K).Modules :=
  (pullback (originalCobleGluedOldProjection K)).obj (Proj.twistingSheaf (planeGrade K) (d : ℤ))

/-- Exact old-boundary consumer for a commuting central seam. The only
geometric inputs are the real seam equation and the two old-module
identifications; the old kernel is eliminated by the verified old H⁰. -/
theorem originalCobleOld_pullback_eq_zero_from_other_arm
    {Z W : Scheme.{u}} (iX : Y K ⟶ Z) (iW : W ⟶ Z)
    (sW : (I K).subscheme ⟶ W) (h : (I K).subschemeι ≫ iX = sW ≫ iW)
    (d : ℕ) (hd : d < 6) (t : ℕ) {A B : Z.Modules}
    (eA : (pullback iX).obj A ≅ A₀ K t) (eB : (pullback iX).obj B ≅ B₀ K d)
    (a : A ⟶ B) (hw : (pullback iW).map a = 0) :
    (pullback iX).map a = 0 := by
  let e := eA.homCongr eB
  have hseam := iterated_pullback_zero_of_commuting_seam iX iW (I K).subschemeι sW h a hw
  have htransport : (pullback (I K).subschemeι).map (e ((pullback iX).map a)) = 0 := by
    change (pullback (I K).subschemeι).map (eA.inv ≫ (pullback iX).map a ≫ eB.hom) = 0
    simp only [Functor.map_comp, hseam, comp_zero, zero_comp]
  have hz := originalCobleOld_gamma_pullback_hom_eq_zero K d hd t (e ((pullback iX).map a))
    htransport
  have h0 : e 0 = 0 := by
    change eA.inv ≫ 0 ≫ eB.hom = 0
    simp only [zero_comp, comp_zero]
  exact e.injective (hz.trans h0.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
