import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Cover.Open

/-! Finite ideal-sheaf comparison on open charts. Not a claim that
a nonflat closed pullback preserves intersections. -/
namespace BiranII.FiniteIdealSheafOpenCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w v

theorem finite_idealSheaf_open_comap_inf
    {X Y : Scheme.{u}} {ι : Type w} [Finite ι]
    (f : Y ⟶ X) [IsOpenImmersion f] (J : X.IdealSheafData) (K : ι → X.IdealSheafData) :
    (J ⊓ (⨅ i, K i)).comap f = J.comap f ⊓ ⨅ i, (K i).comap f := by
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_inf, Scheme.IdealSheafData.ideal_iInf, Pi.inf_apply,
    iInf_apply, Ideal.comap_inf, Ideal.comap_iInf]

theorem idealSheaf_ext_of_openCover_comap
    {X : Scheme.{u}} (C : X.OpenCover.{v}) (I J : X.IdealSheafData)
    (h : ∀ i : C.I₀, I.comap (C.f i) = J.comap (C.f i)) : I = J := by
  let D := C.bind (fun i => (C.X i).affineCover)
  let hAffine (a : D.I₀) : IsAffine (D.X a) :=
    inferInstanceAs (IsAffine ((C.X a.1).affineCover.X a.2))
  let V (a : D.I₀) : (D.X a).affineOpens :=
    let _ : IsAffine (D.X a) := hAffine a
    ⟨⊤, isAffineOpen_top _⟩
  let U (a : D.I₀) : X.affineOpens :=
    ⟨(D.f a) ''ᵁ V a, (V a).property.image_of_isOpenImmersion (D.f a)⟩
  have hU (a : D.I₀) : (U a).val = (D.f a).opensRange :=
    (D.f a).image_top_eq_opensRange
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U (by simpa only [hU] using Scheme.OpenCover.iSup_opensRange D)
  intro a
  let f : D.X a ⟶ X := D.f a
  have hRes : I.comap f = J.comap f := by
    change I.comap (((C.X a.1).affineCover.f a.2) ≫ C.f a.1) =
      J.comap (((C.X a.1).affineCover.f a.2) ≫ C.f a.1)
    simp only [Scheme.IdealSheafData.comap_comp, h a.1]
  have hv := congrArg (fun K : (D.X a).IdealSheafData => K.ideal (V a)) hRes
  have hI := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I f (V a)
  have hJ := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J f (V a)
  have hEq : (I.ideal (U a)).comap (f.appIso (V a)).inv.hom =
      (J.ideal (U a)).comap (f.appIso (V a)).inv.hom :=
    hI.symm.trans (hv.trans hJ)
  exact (Ideal.comap_injective_of_surjective (f.appIso (V a)).inv.hom
    (ConcreteCategory.bijective_of_isIso (f.appIso (V a)).inv).2) hEq

end
end BiranII.FiniteIdealSheafOpenCover
