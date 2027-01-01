import EPIPaperICommonApplicationReadPolynomialAtMark

/-! Normalize both labels at once by applying one linear substitution to every form in the net. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.ProjCoordinates (space graded lin inclusion dehom affineRead)
open EPI.Incidence.Coble.SectionCurve (form twist patch fraction)
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.CobleOppositeRuling
open Proj.twistingSheaf BinaryFrame
open EPI.Incidence.Coble.FirstNormalNativeConductor
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {d : ℕ}
open SectionCurve (read_fraction parameter parameter_over)
open ProjCoordinates (single standard)
open EPI.Incidence.Coble.PlaneBlowup (ray)
open EPI.Incidence.Coble.Copies (SpecOf)

open EPI.Incidence.Coble.MarkLine (rationalAt valueAt)
open MvPolynomial

open scoped Matrix
open EPI.Elliptic.MarkedCubic (value)


theorem normalized_eval₂ {S : Type*} [CommRing S] (φ : K →+* S) (b c : K) (F : BinaryForm K d) (x y : S) :
    eval₂Hom φ ![x,y] (homogeneousRulingChange d b c 0 1 F).val =
      eval₂Hom φ ![φ b*x+φ c*y,y] F.val := by
  have q : (eval₂Hom φ ![x,y]).comp (rulingChange b c 0 1).toRingHom = eval₂Hom φ ![φ b*x+φ c*y,y] := by
    ext j
    · change eval₂Hom φ _ (aeval (rulingRows b c 0 1) (C j)) = eval₂Hom φ _ (C j)
      rw [aeval_C,MvPolynomial.algebraMap_eq,eval₂Hom_C,eval₂Hom_C]
    · change eval₂Hom φ _ (aeval (rulingRows b c 0 1) (X j)) = eval₂Hom φ _ (X j)
      rw [aeval_X,eval₂Hom_X']
      fin_cases j
      · change eval₂Hom φ ![x,y] (C b * X 0 + C c * X 1) = φ b*x+φ c*y
        simp
      · change eval₂Hom φ ![x,y] (C (0:K) * X 0 + C (1:K) * X 1) = y
        simp
  exact DFunLike.congr_fun q F.val

theorem normalized_eval (b c : K) (F : BinaryForm K d) (x y : K) :
    eval ![x,y] (homogeneousRulingChange d b c 0 1 F).val =
      eval ![b*x+c*y,y] F.val :=
  normalized_eval₂ (RingHom.id K) b c F x y

theorem normalized_value (b c : K) (F : BinaryForm K 3) (x : K) :
    EPI.Elliptic.MarkedCubic.value (homogeneousRulingChange 3 b c 0 1 F) x 1 =
      eval (ray 1 (c+x*b)) F.val := by
  unfold EPI.Elliptic.MarkedCubic.value
  rw [normalized_eval,mul_one,mul_comm b,add_comm]
  have q : ![c+x*b,1] = ray 1 (c+x*b) := by funext j;fin_cases j <;> rfl
  rw [q]

end
end EPI.Incidence.Coble.TwoWeights.Applications
