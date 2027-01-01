import EPIPaperICommonNormalDiskUniformizer093
import EPIExtensionMiddle

/-! Paper I, Section 2. Transport the extension class back to the full disk, with its first arrow fixed. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open TangentBase Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open Scheme.IdealSheafData
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix EPI.PolynomialJet
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! A conormal extension with a specified first map. -/
open CategoryTheory.Limits
variable {E F : Scheme.{u}} [E.Over (Spec (.of K))] {L : E.Modules}
  (M : Realized K L) (j : E ⟶ F) [IsClosedImmersion j]

/-- The middle term is the actual conormal, and the first arrow is
fixed by the indicated function. Only the final line quotient is chosen. -/
def AtParameter (s : Γ(F,⊤)) (S : M.rows → Prop) : Prop :=
  ∃ (hz : (M.through j).appTop s = 0)
    (b : M.inFamily j ⟶ conormal M.ideal)
    (z : linearTerm (M.through j) s hz ≫ b = 0)
    (h : (ShortComplex.mk _ b z).ShortExact), S ⟨_,_,b,z,h⟩

theorem fixed_first [IsIntegral E] {s : Γ(F,⊤)} (T : Thickening s (central j))
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf F) (e : L ≅ (Scheme.Modules.pullback j).obj N.obj)
    (hp : T.p = quotient j) :
    AtParameter M j s (fun R => M.velocityClass j T N e = M.cls R) := by
  obtain ⟨a,b,z,h,u,hz,t⟩ := parameter_row M j T N e hp
  subst a
  exact ⟨hz,b,z,h,u⟩
end

section
/-! An extension in a specified class is realized on the original whole disk. -/
open CategoryTheory.Limits
open Copies (SpecOf)
variable {E F B : Scheme.{u}} [E.Over (Spec (.of K))] {L : E.Modules}
  (M : Realized K L) (j : E ⟶ F) [IsClosedImmersion j] (k : F ⟶ B)
  (u₁ : F ⟶ SpecOf (D K)) (p : B ⟶ SpecOf (PowerSeries K))
  (sq : IsPullback k u₁ p (firstTime K))
  (z : E ⟶ SpecOf K) (h : j ≫ u₁ = z ≫ ofRing (Transverse.residue K))
  [IsClosedImmersion k]

include sq h in
/-- Transport an entire class of extensions to the disk, with the
conormal element of its uniformizer built into the result. -/
theorem whole_row (D₀ : M.rows)
    (c : AtParameter M j (parameterOn K u₁) (fun R => R.Same D₀))
    (S : M.rows → Prop) (act : ∀ R : M.rows, R.Same D₀ → S R) :
    AtParameter M (j ≫ k) (baseScalar p PowerSeries.X) S := by
  obtain ⟨w,b,r,t,d⟩ := c
  let e := fullComparison M j k u₁ p sq z h
  obtain ⟨v,hv⟩ := full_parameter M j k u₁ p sq z h w
  let A : M.rows := ⟨_,linearTerm (M.through j) (parameterOn K u₁) w,b,r,t⟩
  obtain ⟨a',b',r',t',ha,hb⟩ := A.middle (𝟭 _) (M:=M.inFamily (j ≫ k)) e
  have e' : a' = linearTerm (M.through (j ≫ k)) (baseScalar p PowerSeries.X) v :=
    (cancel_mono e.hom).mp (Eq.trans ha hv.symm)
  subst a'
  exact ⟨v,b',r',t',act _ (Same.trans (S:=A) ⟨e,hv,hb⟩ d)⟩
end

section
/-! Read a prescribed extension class while keeping the base coordinate. -/
open CategoryTheory.Limits
variable {E F : Scheme.{u}} [E.Over (Spec (.of K))] {L : E.Modules}
  (M : Realized K L) (j : E ⟶ F) [IsClosedImmersion j]

theorem jet_row [IsIntegral E] {s : Γ(F,⊤)} (T : Thickening s (central j))
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf F) (e : L ≅ (Scheme.Modules.pullback j).obj N.obj)
    (hp : T.p = quotient j) (D₀ : M.rows) (q : M.velocityClass j T N e = M.cls D₀) :
    AtParameter M j s (fun R => R.Same D₀) := by
  obtain ⟨w,b,r,t,d⟩ := fixed_first M j T N e hp
  exact ⟨w,b,r,t,((classify_conormal M.cartier).2.1 _ D₀).mpr (d.symm.trans q)⟩
end

end
end EPI.Incidence.Coble.NormalPencil
