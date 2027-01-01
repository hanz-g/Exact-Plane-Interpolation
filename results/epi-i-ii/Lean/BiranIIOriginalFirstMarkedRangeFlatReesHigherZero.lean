import BiranIINativeFlatOriginReesIdealTransport
import BiranIIOriginalFirstMarkedFlatReesOriginExtension

/-! Original exact marked range HigherZero, with the native Rees
result type named at the simple ring level. This reads the actual
unique marked coordinate extension and already checked ideal
transport. It does not unfold the dependent Proj equality inside
the original large scheme telescope. -/
namespace BiranII.OriginalFirstMarkedFlatReesAcyclic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterAffineRange
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

def NativeMarkedRangeReesHigherZeroClaim (C : Type u) [CommRing C] (K : Ideal C) : Prop :=
  ∀ n : ℕ, Subsingleton (Cohomology (SheafOfModules.unit (Proj (reesAlgebra.grade K)).ringCatSheaf) (n+1))

theorem actual_original_first_marked_range_flat_rees_higher_zero
    {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) {ι : Type w} [Finite ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k))) (i : ι)
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (I : (pullback π (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hp : Set.range (p i) ⊆ Set.range v)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hEt : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)))
    (hKer : RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i)).toRingHom =
        Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (C : Type u) [CommRing C]
    (r : Γ(pullback π (originalParameterProjection k),
      (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val) →+* C)
    (hr : r.Flat) :
    NativeMarkedRangeReesHigherZeroClaim C ((I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv))).map r) := by
  obtain ⟨f,hf,hK⟩ :=
    BiranII.OriginalFirstMarkedFlatReesOriginExtension.actual_original_first_marked_range_flat_origin_extension
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (hp := hp) (coord := coord) (hEt := hEt) (hKer := hKer) C r hr
  exact BiranII.NativeFlatOriginReesIdealTransport.actual_native_flat_origin_rees_higher_zero_of_ideal_eq k C
    ((I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv))).map r) f hf hK

end
end BiranII.OriginalFirstMarkedFlatReesAcyclic
