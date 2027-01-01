import BiranIISelectedHorizontalMarkedLiteralFixedData
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

/-! Rigid actual marked chart endpoint and projection transport.
The same local ring, center, horizontal module and coordinate
witnesses survive change of the one provably equal projection. -/
namespace BiranII.NativeSelectedHorizontalMarkedTransport
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization reesAlgebra
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def NativeSelectedHorizontalMarkedChart
    {E B : Scheme.{u}} (p : B ⟶ E) (T : CommRingCat.{u}) (J : Ideal T)
    (U : E.Opens) (D : E.IdealSheafData) (H : B.Modules) (n : ℕ) : Prop :=
  ∃ (j : Spec T ⟶ E) (l : Proj (grade J) ⟶ B) (x : Fin 2 → T),
    IsOpenImmersion j ∧ Set.range j = (U : Set ↥E) ∧
    IsOpenImmersion l ∧ IsPullback (Proj.toSpecCoeff (grade J)) l j p ∧
    D.comap j = ofIdealTop (J.map (Scheme.ΓSpecIso T).inv.hom) ∧
    (∀ k', x k' ∈ J) ∧ Ideal.span (Set.range x) = J ∧
    Ideal.span ({x 0,x 1} : Set T) = J ∧
    Nonempty ((Scheme.Modules.pullback l).obj H ≅ Proj.twistingSheaf (grade J) (n : ℤ))

theorem actual_native_transport_marked_chart_same_projection
    {E B Eold Bold : Scheme.{u}} (e : E ⟶ Eold) [Mono e]
    (b : B ⟶ Bold) (p₀ : Bold ⟶ Eold) (p : B ⟶ E)
    (HS : IsPullback b p p₀ e) (T : CommRingCat.{u}) (J : Ideal T)
    (U : E.Opens) (D : E.IdealSheafData) (H : B.Modules) (n : ℕ)
    (hNew : ∃ (p' : B ⟶ E) (j : Spec T ⟶ E) (l : Proj (grade J) ⟶ B) (x : Fin 2 → T),
      IsPullback b p' p₀ e ∧
      Set.range j = (U : Set ↥E) ∧ IsPullback (Proj.toSpecCoeff (grade J)) l j p' ∧
      IsOpenImmersion j ∧ IsOpenImmersion l ∧
      D.comap j = ofIdealTop (J.map (Scheme.ΓSpecIso T).inv.hom) ∧
      (∀ k', x k' ∈ J) ∧ Ideal.span (Set.range x) = J ∧
      Ideal.span ({x 0,x 1} : Set T) = J ∧
      Nonempty ((Scheme.Modules.pullback l).obj H ≅ Proj.twistingSheaf (grade J) (n : ℤ))) :
    NativeSelectedHorizontalMarkedChart p T J U D H n := by
  obtain ⟨p',j,l,x,H',hr,hC,hj,hl,hId,hx,hJ,hPair,hH⟩ := hNew
  have hp : p' = p := (cancel_mono e).mp (H'.w.symm.trans HS.w)
  exact ⟨j,l,x,hj,hr,hl,hp ▸ hC,hId,hx,hJ,hPair,hH⟩

end
end BiranII.NativeSelectedHorizontalMarkedTransport
