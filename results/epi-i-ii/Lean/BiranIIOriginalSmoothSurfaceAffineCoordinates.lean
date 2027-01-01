import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.RingHom.StandardSmooth

namespace BiranII.OriginalSmoothSurfaceAffineCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable [SmoothOfRelativeDimension 2 π]

theorem actual_smooth_surface_affine_coordinate_chart_on_open
    (U : Y.Opens) (x : U.toScheme) :
    ∃ (V : U.toScheme.Opens) (hV : IsAffineOpen V),
      x ∈ V ∧
      let A : CommRingCat.{u} := Γ(U.toScheme,V)
      let j : Spec A ⟶ Y := hV.fromSpec ≫ U.ι
      ∃ b : k →+* A,
        let _ : Algebra k A := b.toAlgebra
        ∃ coord : MvPolynomial (Fin 2) k →ₐ[k] A,
          IsOpenImmersion j ∧ Set.range j ⊆ (U : Set Y) ∧
          U.ι x ∈ Set.range j ∧
          j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)) ∧
          Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)) := by
  let fU := U.ι ≫ π
  let _ : SmoothOfRelativeDimension 0 U.ι := inferInstance
  let _ : SmoothOfRelativeDimension 2 fU :=
    inferInstanceAs (SmoothOfRelativeDimension (0+2) (U.ι ≫ π))
  obtain ⟨W,hW,V,hV,hx,e,hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 2) (f := fU) x
  have hmem : fU x ∈ W := e hx
  have hWtop : W = ⊤ := top_unique (by
    intro y _
    have hy : y = fU x := Subsingleton.elim _ _
    rw [hy]
    exact hmem)
  subst W
  let A : CommRingCat.{u} := Γ(U.toScheme,V)
  let j : Spec A ⟶ Y := hV.fromSpec ≫ U.ι
  let eK : k ≃+* Γ(Spec (CommRingCat.of k),⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  let b : k →+* A := (fU.appLE ⊤ V e).hom.comp eK.toRingHom
  let _ : Algebra k A := b.toAlgebra
  have hb : b.IsStandardSmoothOfRelativeDimension 2 :=
    hf.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv eK)
  obtain ⟨φ,hφC,hφEta⟩ := hb.exists_etale_mvPolynomial
  let coord : MvPolynomial (Fin 2) k →ₐ[k] A :=
    { φ with
      commutes' := fun c => congrArg (fun m : k →+* A => m c) hφC }
  let _ : IsOpenImmersion (hV.fromSpec : Spec A ⟶ U.toScheme) := inferInstance
  have hj : IsOpenImmersion j := inferInstance
  have hSub : Set.range j ⊆ (U : Set Y) := by
    rintro _ ⟨z,rfl⟩
    change U.ι (hV.fromSpec z) ∈ U
    exact (hV.fromSpec z).property
  have hX : U.ι x ∈ Set.range j := by
    have hx' : x ∈ Set.range hV.fromSpec := by
      rw [hV.range_fromSpec]
      exact hx
    obtain ⟨z,hz⟩ := hx'
    exact ⟨z,congrArg U.ι hz⟩
  have hπ : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    have hπ₀ := IsAffineOpen.SpecMap_appLE_fromSpec fU (isAffineOpen_top _) hV e
    rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv] at hπ₀
    change (hV.fromSpec ≫ U.ι) ≫ π = Spec.map (CommRingCat.ofHom b)
    calc
      _ = hV.fromSpec ≫ fU := Category.assoc _ _ _
      _ = Spec.map (fU.appLE ⊤ V e) ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv :=
        hπ₀.symm
      _ = _ := by (rw [← Spec.map_comp]; rfl)
  have hEta : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hφEta
  exact ⟨V,hV,hx,b,coord,hj,hSub,hX,hπ,hEta⟩

end
end BiranII.OriginalSmoothSurfaceAffineCoordinates
