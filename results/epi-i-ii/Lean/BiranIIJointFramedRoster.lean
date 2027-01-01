import BiranIIOriginalSurfaceMarkedFramedCoordinateSelection

/- Simultaneous use of the existing single-centre frame selection. -/

namespace BiranII.JointGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalSmoothSurfaceAffineCoordinates BiranII.OriginalCenteredEtaleCoordinate
open BiranII.OriginalMarkedEtalePrunedAffineChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))

open BiranII.OriginalSurfaceMarkedFramedCoordinateSelection EPI.ActualOpenDualFrame AlgebraicGeometry.Scheme.Modules
theorem framed_charts (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k))) :
    ∃ (A : ι → CommRingCat.{u}) (alg : ∀ i, Algebra k (A i)),
      let _ : ∀ i, Algebra k (A i) := alg
      ∃ (v : ∀ i, Spec (A i) ⟶ Y)
        (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
        (hOpen : ∀ i, IsOpenImmersion (v i)) (hp : ∀ i, Set.range (p i) ⊆ Set.range (v i)),
        let _ : ∀ i, IsOpenImmersion (v i) := hOpen
        ∃ coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i,
          (∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l))) ∧
          (∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))) ∧
          (∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
            (v := v i) (p := p i) (hp := hp i) (π := π) (hv := hv i) (hpk := hbase i)).toRingHom =
            Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j))) ∧
          Nonempty (∀ i, SheafOfModules.unit (v i).opensRange.toScheme.ringCatSheaf ≅
            D₀.restrict (v i).opensRange.ι) := by
  classical
  have H (i : ι) := actual_original_surface_marked_framed_coordinate_selection π p hbase D₀ hD₀ distinct i
  choose A alg v hv hOpen hp coord h using H
  exact ⟨A,alg,v,hv,hOpen,hp,coord,fun i => (h i).1,fun i => (h i).2.1,
    fun i => (h i).2.2.1,⟨fun i => Classical.choice (h i).2.2.2⟩⟩

end
end BiranII.JointGluing
