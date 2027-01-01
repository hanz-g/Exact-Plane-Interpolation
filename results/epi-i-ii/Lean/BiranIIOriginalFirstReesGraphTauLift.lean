import BiranIIOriginalFirstCenterChartRees
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! The actual physical affine Rees chart of the same original first center.
The image ideal and regularity of the graph are explicit proof inputs;
the lift and its actual projection are constructed, not assumed. -/
namespace BiranII.OriginalFirstReesGraphTauLift
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstCenterChartRees reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {k A R : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing R] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Jb" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "Gb" => (reesAlgebra.grade Jb)
local notation "Nb" h:arg => (reesAlgebra.monomialDegreeOne h)
local notation "Hb" h:arg => (HomogeneousLocalization.Away Gb (Nb h))

def originalFirstGraphTauRingLift
    (g : Polynomial A →+* R) (hx : (Polynomial.X : Polynomial A) ∈ Jb)
    (hJ : (Jb).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) :
    let _ : Algebra (Polynomial A) R := g.toAlgebra
    Hb hx →ₐ[Polynomial A] R := by
  let _ : Algebra (Polynomial A) R := g.toAlgebra
  have hle : (Jb).map (algebraMap (Polynomial A) R) ≤
      Ideal.span ({(algebraMap (Polynomial A) R) Polynomial.X} : Set R) := by
    change (Jb).map g ≤ Ideal.span ({g Polynomial.X} : Set R)
    exact hJ.le
  have hs : IsLeftRegular ((algebraMap (Polynomial A) R) Polynomial.X) := hreg
  let e := Ideal.affineBlowupLift Jb (Polynomial.X : Polynomial A)
    (Localization.Away (Polynomial.X : Polynomial A)) hle hs
  exact e.comp
    (reesAlgebra.awayEquivAffineBlowup (Localization.Away (Polynomial.X : Polynomial A)) hx).toAlgHom

def originalFirstGraphTauArrow
    (g : Polynomial A →+* R) (hx : (Polynomial.X : Polynomial A) ∈ Jb)
    (hJ : (Jb).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) : Spec (CommRingCat.of R) ⟶ Proj Gb := by
  let _ : Algebra (Polynomial A) R := g.toAlgebra
  let e : Hb hx →ₐ[Polynomial A] R := originalFirstGraphTauRingLift (v := v) (π := π) (hv := hv) (I := I) g hx hJ hreg
  exact Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Proj.awayι Gb (Nb hx) (reesAlgebra.monomialDegreeOne_mem_grade hx) (by decide : 0 < (1 : ℕ))

theorem actual_original_first_graph_tau_arrow_projection
    (g : Polynomial A →+* R) (hx : (Polynomial.X : Polynomial A) ∈ Jb)
    (hJ : (Jb).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) :
    originalFirstGraphTauArrow (v := v) (π := π) (hv := hv) (I := I) g hx hJ hreg ≫
      Proj.toSpecCoeff (R := Polynomial A) Gb =
    Spec.map (CommRingCat.ofHom g) := by
  let _ : Algebra (Polynomial A) R := g.toAlgebra
  let e : Hb hx →ₐ[Polynomial A] R := originalFirstGraphTauRingLift (v := v) (π := π) (hv := hv) (I := I) g hx hJ hreg
  let j := Proj.awayι Gb (Nb hx) (reesAlgebra.monomialDegreeOne_mem_grade hx)
    (by decide : 0 < (1 : ℕ))
  have he : e.toRingHom.comp (algebraMap (Polynomial A) (Hb hx)) = g :=
    RingHom.ext fun x => (e.commutes x : e (algebraMap (Polynomial A) (Hb hx) x) = g x)
  have hj : j ≫ Proj.toSpecCoeff (R := Polynomial A) Gb =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial A) (Hb hx))) :=
    Proj.awayι_toSpecCoeff (R := Polynomial A) Gb (reesAlgebra.monomialDegreeOne_mem_grade hx)
      (by decide : 0 < (1 : ℕ))
  change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j) ≫
      Proj.toSpecCoeff (R := Polynomial A) Gb = Spec.map (CommRingCat.ofHom g)
  rw [Category.assoc, hj, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]

end
end BiranII.OriginalFirstReesGraphTauLift
