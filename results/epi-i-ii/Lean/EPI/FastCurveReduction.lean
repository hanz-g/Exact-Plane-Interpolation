import EPI.FastCurveKernel

/-! Reduction of an effective class on the geometric Laurent fiber. The nonzero residue is chosen, not prescribed. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {M : Type*} [Field M]

open BiranII

theorem reduce_section (m : MarkedPair (standard K) v v₀) (t : Effective v₀ a) :
    ∃ (f : R K) (g : R (Geometric K)), f ≠ 0 ∧ g ∈ sections v₀ a ∧ Coeff (standard K) f g := by
  obtain ⟨_,g,h,r⟩ := t
  obtain ⟨d,k⟩ := mem_sections.mp h
  have e : g ∈ LinearMap.range (EPI.PolynomialJet.polynomial _ (a.1.toNat+1)) := by
    rwa [polynomial_range,mem_restrictTotalDegree]
  obtain ⟨c,rfl⟩ := e
  have l := jet_apply (ordersOf a) v₀ _ c
  rw [(atSites_iff_ideal c _ v₀).mpr k,map_zero] at l
  have w : packSource _ _ c ≠ 0 := fun b =>
    r (by rw [(packSource _ _).injective (b.trans (map_zero _).symm),map_zero])
  obtain ⟨x,y,q,t,j⟩ := geometric_kernel (m.entries _ _) ⟨_,w,l⟩
  obtain ⟨u,rfl⟩ := (packSource _ _).surjective x
  obtain ⟨z,rfl⟩ := (packSource _ _).surjective y
  rw [jet_apply,map_eq_zero_iff _ (packTarget _ _).injective] at t
  refine ⟨_,_,?_,mem_sections.mpr ⟨polynomial_degree z,(atSites_iff_ideal z _ v₀).mp t⟩,
    packed_coeff j⟩
  intro p
  exact q (by rw [polynomial_injective _ _ (p.trans (map_zero _).symm),map_zero])

end
end EPI.Incidence.Coble.FastCurve
