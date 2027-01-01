import EPIPaperIScalarAffineTimeEquation

/-! A section and one point on the bridge suffice to derive the prime and simple factorization on the affine chart. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u

variable {X Y Z : Scheme.{u}} {U V : X.Opens}
open EPI.Incidence.Coble.Copies (SpecOf)
open EPI.Incidence.Coble
variable {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
variable (π : X ⟶ SpecOf R) (Q : SpecOf R ⟶ X)
variable (i : Y ⟶ X) (j : Z ⟶ X)



theorem time_along_component [IsIntegral X] [AlgebraicGeometry.IsReduced Y] [IsIntegral Z]
    [QuasiCompact i] [QuasiCompact j] (w : Z ⟶ Y) (fac : w ≫ i = j)
    (h : Q ≫ π = 𝟙 _) {t : R} (nt : t ≠ 0)
    (e : i.ker = (Hypersurface.principal t).comap π)
    (D : X.affineOpens) (u : Γ(X,D.val)) (g : j.ker.ideal D = Ideal.span {u})
    (hd : Nonempty (j ⁻¹ᵁ D.val)) :
    Prime u ∧ ∃ r : Γ(X,D.val), openCoeff π D.val t = u*r ∧ ¬ u ∣ r := by
  have hv : Nonempty D.val := hd.map fun z => ⟨j z.val,z.property⟩
  have eq := (congrArg (fun I : X.IdealSheafData => I.ideal D) e).trans (coeff_ideal π D t)
  rw [Scheme.Hom.ker_apply] at g eq
  have n : openCoeff π D.val t ≠ 0 :=
    (map_ne_zero_iff (openCoeff π D.val) (coeff_injective π Q h D.val)).mpr nt
  refine simple_time _ _ _ _ n eq g ?_
  have z : i.app D.val (openCoeff π D.val t) = 0 := by
    rw [← RingHom.mem_ker,eq,Ideal.mem_span_singleton]
  change j.app D.val _ = _
  rw [← fac,Scheme.Hom.comp_app]
  exact (congrArg (w.app (i ⁻¹ᵁ D.val)).hom z).trans (map_zero _)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
