import EPIActualNativeFrameTransport
import BiranIIOriginalSurfaceMarkedCoordinateSelection

namespace BiranII.OriginalSurfaceMarkedFramedCoordinateSelection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalSmoothSurfaceAffineCoordinates BiranII.OriginalCenteredEtaleCoordinate
open BiranII.OriginalMarkedEtalePrunedAffineChart
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))

theorem actual_original_surface_marked_framed_coordinate_selection
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k))) (i : ι) :
    ∃ (A : CommRingCat.{u}) (alg : Algebra k A),
      let _ : Algebra k A := alg
      ∃ (v : Spec A ⟶ Y)
        (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
        (hOpen : IsOpenImmersion v) (hp : Set.range (p i) ⊆ Set.range v),
        let _ : IsOpenImmersion v := hOpen
        ∃ coord : MvPolynomial (Fin 2) k →ₐ[k] A,
          (∀ l : ι, l ≠ i → Disjoint (Set.range v) (Set.range (p l))) ∧
          Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)) ∧
          RingHom.ker (originalSurfaceAffinePointCoeff
            (v := v) (p := p i) (hp := hp) (π := π) (hv := hv) (hpk := hbase i)).toRingHom =
            Ideal.span (Set.range fun j : Fin 2 => coord (MvPolynomial.X j)) ∧
          Nonempty (SheafOfModules.unit v.opensRange.toScheme.ringCatSheaf ≅ D₀.restrict v.opensRange.ι) := by
  obtain ⟨W,_hW,hxW,⟨eW⟩⟩ := hD₀ ⊤ (p i (⊥ : PrimeSpectrum k)) (TopologicalSpace.Opens.mem_top _)
  obtain ⟨A,alg,v,hv,hOpen,hp,coord,hAvoid,hEtale,hKer,hSub⟩ :=
    BiranII.OriginalSurfaceMarkedCoordinateSelection.actual_original_surface_marked_coordinate_in_neighbourhood
      π p hbase distinct i W hxW
  let _ : IsOpenImmersion v := hOpen
  exact ⟨A,alg,v,hv,hOpen,hp,coord,hAvoid,hEtale,hKer,⟨restrictNativeFrame D₀ (homOfLE hSub) eW⟩⟩

end
end BiranII.OriginalSurfaceMarkedFramedCoordinateSelection
