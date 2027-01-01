import EPIOneMarkedReesOverlap
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! The weighted ideal on the genuine one-mark affine Rees scheme. This file identifies its
actual ideal of sections on both original D₊ opens and gives both actual structure-sheaf
restriction squares. It does not glue sections. -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace EPIOneMarkedRees.IdealSections
open EPIOneMarkedRees.Overlap
noncomputable section
variable {K : Type*} [Field K]

abbrev ReesScheme (p : K × K) := Proj (actualGrading p)
abbrev BaseScheme (K : Type*) [Field K] := Spec (CommRingCat.of (R K))

def projection (p : K × K) : ReesScheme p ⟶ BaseScheme K :=
  Proj.toSpecCoeff (actualGrading p)

def chartOpen (p : K × K) (i : Fin 2) : (ReesScheme p).Opens :=
  Proj.basicOpen (actualGrading p) (degreeOne p i)

def overlapOpen (p : K × K) : (ReesScheme p).Opens :=
  Proj.basicOpen (actualGrading p) (productDegreeTwo p)

theorem overlapOpen_eq_inf (p : K × K) :
    overlapOpen p = chartOpen p 0 ⊓ chartOpen p 1 :=
  Proj.basicOpen_mul (actualGrading p) (degreeOne p 0) (degreeOne p 1)

theorem overlapLELeft (p : K × K) : overlapOpen p ≤ chartOpen p 0 :=
  Proj.basicOpen_mono (actualGrading p) (degreeOne p 0) (productDegreeTwo p)
    ⟨degreeOne p 1, rfl⟩

theorem overlapLERight (p : K × K) : overlapOpen p ≤ chartOpen p 1 :=
  Proj.basicOpen_mono (actualGrading p) (degreeOne p 1) (productDegreeTwo p)
    ⟨degreeOne p 0, mul_comm (degreeOne p 0) (degreeOne p 1)⟩

theorem chartOpen_isAffine (p : K × K) (i : Fin 2) : IsAffineOpen (chartOpen p i) :=
  Proj.isAffineOpen_basicOpen (actualGrading p) (degreeOne p i)
    (degreeOne_mem p i) Nat.one_pos

def chartSectionsHom (p : K × K) (i : Fin 2) :
    CommRingCat.of (NativeChart p i) ⟶ Γ(ReesScheme p, chartOpen p i) :=
  Proj.awayToSection (actualGrading p) (degreeOne p i)

def overlapSectionsHom (p : K × K) :
    CommRingCat.of (NativeOverlap p) ⟶ Γ(ReesScheme p, overlapOpen p) :=
  Proj.awayToSection (actualGrading p) (productDegreeTwo p)

def chartSectionsIso (p : K × K) (i : Fin 2) :
    CommRingCat.of (NativeChart p i) ≅ Γ(ReesScheme p, chartOpen p i) :=
  Proj.basicOpenIsoAway (actualGrading p) (degreeOne p i) (degreeOne_mem p i) Nat.one_pos

theorem chartSectionsIso_hom_eq (p : K × K) (i : Fin 2) :
    (chartSectionsIso p i).hom = chartSectionsHom p i := rfl

def weightedIdealSheaf (p : K × K) (m : ℕ) : (ReesScheme p).IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop
    ((markedIdeal p ^ m).map (Scheme.ΓSpecIso (CommRingCat.of (R K))).inv.hom)).comap
      (projection p)

theorem chart_coeff_readback (p : K × K) (i : Fin 2) (t : R K) :
    (ReesScheme p).presheaf.map (homOfLE (show chartOpen p i ≤ ⊤ from le_top)).op
        ((projection p).appTop ((Scheme.ΓSpecIso (CommRingCat.of (R K))).inv t)) =
      chartSectionsHom p i (nativeCoeff p i t) := by
  change (projection p).appLE ⊤ (chartOpen p i) le_top
      ((Scheme.ΓSpecIso (CommRingCat.of (R K))).inv t) = _
  exact Proj.toSpecCoeff_appLE_basicOpen (actualGrading p) (degreeOne_mem p i) Nat.one_pos t

theorem weightedChart_sections_eq (p : K × K) (m : ℕ) (i : Fin 2) :
    (weightedIdealSheaf p m).sections (chartOpen p i) =
      ((markedIdeal p ^ m).map (nativeCoeff p i)).map (chartSectionsHom p i).hom := by
  rw [weightedIdealSheaf, Scheme.IdealSheafData.comap_ofIdealTop,
    Scheme.IdealSheafData.sections_eq_ideal _ ⟨chartOpen p i, chartOpen_isAffine p i⟩,
    Scheme.IdealSheafData.ofIdealTop_ideal]
  simp only [Ideal.map_map]
  apply congrArg (fun ψ : R K →+* Γ(ReesScheme p, chartOpen p i) =>
    (markedIdeal p ^ m).map ψ)
  apply RingHom.ext
  intro t
  exact chart_coeff_readback p i t

theorem chartSection_mem_weighted_iff (p : K × K) (m : ℕ) (i : Fin 2) (z : NativeChart p i) :
    chartSectionsHom p i z ∈ (weightedIdealSheaf p m).sections (chartOpen p i) ↔
      z ∈ (markedIdeal p ^ m).map (nativeCoeff p i) := by
  rw [weightedChart_sections_eq]
  have hcat : Function.Bijective (chartSectionsIso p i).hom :=
    ConcreteCategory.bijective_of_isIso (chartSectionsIso p i).hom
  have hbij : Function.Bijective (chartSectionsHom p i).hom := by
    rw [← chartSectionsIso_hom_eq]
    exact hcat
  change z ∈ (((markedIdeal p ^ m).map (nativeCoeff p i)).map (chartSectionsHom p i).hom).comap
    (chartSectionsHom p i).hom ↔ _
  rw [Ideal.comap_map_of_bijective (chartSectionsHom p i).hom hbij]

theorem left_sections_restriction (p : K × K) :
    CommRingCat.ofHom (restrictLeft p) ≫ overlapSectionsHom p =
      chartSectionsHom p 0 ≫ (ReesScheme p).presheaf.map (homOfLE (overlapLELeft p)).op :=
  Proj.awayMap_awayToSection (actualGrading p) (degreeOne_mem p 1)
    (rfl : productDegreeTwo p = degreeOne p 0 * degreeOne p 1)

theorem right_sections_restriction (p : K × K) :
    CommRingCat.ofHom (restrictRight p) ≫ overlapSectionsHom p =
      chartSectionsHom p 1 ≫ (ReesScheme p).presheaf.map (homOfLE (overlapLERight p)).op :=
  Proj.awayMap_awayToSection (actualGrading p) (degreeOne_mem p 0)
    (mul_comm (degreeOne p 0) (degreeOne p 1) :
      productDegreeTwo p = degreeOne p 1 * degreeOne p 0)

end
end EPIOneMarkedRees.IdealSections
