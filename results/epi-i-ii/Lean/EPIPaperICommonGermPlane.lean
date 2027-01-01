import EPIPlaneCenteredSeries
import EPI.SeamIntegralFiberTransform
import EPIPaperICommonOneSidedEndpoints

/-! A primitive plane branch with parameter the other equation is dense in the plane curve. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}


def plane (ρ : Coord s →ₐ[K] PowerSeries S) : SpecOf (PowerSeries S) ⟶ ProjectiveMarks.Plane K :=
  Spec.map (CommRingCat.ofHom (ρ.toRingHom.comp (res s).toRingHom)) ≫ front K

theorem plane_image [Infinite K] (k : Function.Injective ρ) (n : s ≠ 0) :
    (plane ρ).ker = FiberEquation.member s.totalDegree s := by
  rw [image_plane n rfl,plane,Scheme.Hom.ker_comp,Scheme.Hom.ker_comp]
  congr 1
  have l : RingHom.ker (ρ.toRingHom.comp (res s).toRingHom) = ideal s := by
    ext x
    rw [RingHom.mem_ker,RingHom.comp_apply]
    exact (show ρ (res s x) = 0 ↔ _ by rw [← map_zero ρ,k.eq_iff]; exact Ideal.Quotient.eq_zero_iff_mem)
  have r : (Spec.map (CommRingCat.ofHom (ρ.toRingHom.comp (res s).toRingHom))).ker =
      BlowCenter.sheaf (RingHom.ker (ρ.toRingHom.comp (res s).toRingHom)) :=
    Scheme.Hom.ker_Spec_map _
  rw [r,l]
  exact JacobianOpen.cut_ideal _

def centre (S : Type u) [Field S] : SpecOf S ⟶ SpecOf (PowerSeries S) :=
  Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)

theorem plane_special (h : AtPoint ρ P) :
    centre S ≫ plane ρ = Spec.map (CommRingCat.ofHom (algebraMap K S)) ≫ markedPoint P := by
  unfold centre plane markedPoint atMark
  rw [← Category.assoc, ← Category.assoc,← Spec.map_comp,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  have : PowerSeries.constantCoeff.comp (ρ.toRingHom.comp (res s).toRingHom) =
      (algebraMap K S).comp (MvPolynomial.eval P) := RingHom.ext h
  rw [this]

end
end EPI.Incidence.Coble.TwoWeights.Branch
