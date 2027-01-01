import EPIPaperIActualInitialWeightIdealRemainderShift
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! Multiplication on the same ideal sheaves, tested on a single affine cover of the ambient scheme. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits RingTheory.Sequence
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X : Scheme.{u}} {ι : Type v} {A B A' B' : X.IdealSheafData}


abbrev scalarAt (t : Γ(X,⊤)) (r : ℕ) (U : X.Opens) : Γ(X,U) :=
  (X.presheaf.map U.leTop.op t : Γ(X,U))^r

abbrev act (A : X.IdealSheafData) (t : Γ(X,⊤)) (r : ℕ) :=
  A.sheafι ≫ globalSectionsSmul _ (t^r)

abbrev underlying (A : X.IdealSheafData) (U : X.Opens) (s : Γ(A.sheaf,U)) : Γ(X,U) :=
  A.sheafι.app U s

theorem act_read (t : Γ(X,⊤)) (r : ℕ) (U : X.Opens) (s : Γ(A.sheaf,U)) :
    ((act A t r).app U s : Γ(X,U)) = scalarAt t r U * underlying A U s := by
  change (X.presheaf.map U.leTop.op).hom (t^r) * underlying A U s = _
  exact congrArg (fun z : Γ(X,U) => z * underlying A U s) (_root_.map_pow (X.presheaf.map U.leTop.op).hom t r)

theorem affine_mem (U : X.affineOpens) (s : Γ(A.sheaf,U.val)) :
    (A.sheafι.app U.val s : Γ(X,U.val)) ∈ A.ideal U :=
  A.sections_eq_ideal U ▸ A.sheafι_app_mem U.val s

theorem on_ideals (t : Γ(X,⊤)) (r : ℕ)
    (U : ι → X.affineOpens) (h : ⨆ i, (U i).val = ⊤)
    (m : ∀ i, ∀ y ∈ A.ideal (U i), scalarAt t r (U i).val * y ∈ B.ideal (U i)) :
    ∃ φ : A.sheaf ⟶ B.sheaf, φ ≫ B.sheafι = act A t r := by
  apply ((act A t r).imageIdealSheaf_le_iff B).mp
  apply Scheme.IdealSheafData.le_of_iSup_eq_top U h
  intro i y hy
  obtain ⟨s,rfl⟩ := ((act A t r).mem_imageIdeal (U:=(U i).val)).mp hy
  exact (act_read (A:=A) t r _ s).symm ▸ m i _ (affine_mem (U i) s)

variable (hA : A' ≤ A) (hB : B' ≤ B)
abbrev modLayer {P P' : X.IdealSheafData} (p : P' ≤ P) := cokernel (P'.sheafHomOfLE p)
abbrev readLayer {P P' : X.IdealSheafData} (p : P' ≤ P) := cokernel.π (P'.sheafHomOfLE p)

theorem affine_layer (U : X.affineOpens) :
    Function.Surjective ((readLayer hA).app U.val) ∧
      ∀ s : Γ(A.sheaf,U.val), (readLayer hA).app U.val s = 0 ↔
        (A.sheafι.app U.val s : Γ(X,U.val)) ∈ A'.ideal U := by
  let f := A'.sheafHomOfLE hA
  have t : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  have e := shortExact_map_sectionsFunctor t U.property
  refine ⟨e.moduleCat_surjective_g,fun s => ?_⟩
  rw [← A'.sections_eq_ideal,← A'.mem_range_sheafHomOfLE_app_iff hA]
  exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp e.exact) s

end
end EPIPaperI.ActualInitialWeightIdeals
