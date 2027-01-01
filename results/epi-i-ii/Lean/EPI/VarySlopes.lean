import EPI.VaryDifference

/-! The difference quotient relative to constant coefficients specializes coefficient by coefficient. Its polynomial and homogeneous parts are exact, including zero coefficients. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}

variable {a b : Rat K} {a' b' : Rat L}

variable {w r g y : Levels → R K} {w' r' g' y' : Levels → R L}
variable {A : Arc π} {φ : K →+* L} {df : R K}


def Constants (A : Arc π) (φ : K →+* L) := ∀ c : K, Lead A c 0 (φ c)

theorem series_constants {σ : PowerSeries K →+* L} (t : Function.Injective σ) :
    Constants (seriesArc t) (σ.comp PowerSeries.C) := by
  intro c
  refine ⟨PowerSeries.C c,?_,rfl⟩
  change jet (PowerSeries.constantCoeff (PowerSeries.C c)) (PowerSeries.coeff 1 (PowerSeries.C c)) =
    jet c 0
  simp

theorem subtract_constant {a b : K} {u : L} (t : Constants A φ) (h : Lead A a b u) :
    Lead A 0 b (u - φ a) := by
  obtain ⟨c,v,rfl⟩ := h
  obtain ⟨d,w,y⟩ := t a
  refine ⟨c-d,?_,by rw [map_sub,y]⟩
  rw [map_sub,v,w]
  change jet (a-a) (b-0) = jet 0 b
  rw [sub_self,sub_zero]

theorem slope (t : Constants A φ) (h : Expansion A f df f') :
    Coeff π df (A.step⁻¹ • (f' - MvPolynomial.map φ f)) := by
  intro i
  rw [AddMonoidAlgebra.coeff_smul,AddMonoidAlgebra.coeff_sub,
    Finsupp.smul_apply,Finsupp.sub_apply,smul_eq_mul,coeff_map]
  exact (subtract_constant t (h i)).slope

theorem slope_hom (h : Expansion A f df f') (l : f'.IsHomogeneous m) :
    df.IsHomogeneous m := by
  intro i b
  apply l
  intro z
  have a := h i
  rw [z] at a
  exact b a.vanish

theorem expansion_unique {dg : R K} (h : Expansion A f df f') (l : Expansion A f dg f') :
    df = dg := by
  ext i
  obtain ⟨c,v,r⟩ := h i
  obtain ⟨d,w,s⟩ := l i
  have z := π.inj (r.trans s.symm)
  rw [z,w] at v
  exact congrArg TrivSqZeroExt.snd v.symm

end
end EPI.Incidence.Coble.Deform
