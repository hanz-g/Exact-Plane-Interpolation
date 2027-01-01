import EPIEllipticExtensionNormalize
import EPIEllipticExtensionQuotientFromMark

/-! A bare isomorphism to a one-section extension recovers a unique isomorphism of pointed bundles and a unique map on quotients. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules}
open Module


theorem recover_mark (R : ExtRow (unitLine X) B) (S : ExtRow (unitLine X) M)
    (l : finrank K Γ(R.E,⊤) = 1) (m : Subsingleton (B ⟶ R.E))
    (e : R.E ≅ S.E) :
    ∃! g : R.E ≅ S.E, R.i ≫ g.hom = S.i ∧
      ∃! f : B ≅ M, g.hom ≫ S.p = R.p ≫ f.hom := by
  obtain ⟨a,t⟩ := normalized S R l e.symm
  have h : R.i ≫ a.inv = S.i := by rw [← t,Category.assoc,a.hom_inv_id,Category.comp_id]
  refine ⟨a.symm,⟨h,quotient_from_mark R S a.symm h⟩,fun g u => Iso.ext ?_⟩
  apply (cancel_mono e.inv).mp
  apply subline_detects R m
  rw [← Category.assoc,u.1,← Category.assoc]
  exact congrArg (· ≫ e.inv) h.symm

end
end EPI.ExtRow
