import EPI.SeamParameterMembers

/-! Finite principal covers of both standard parameter lines, by the given 23 surface charts. -/
namespace EPI.Incidence.Coble.ParameterOpen
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open MvPolynomial Image EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.PlaneBlowup
variable {K A B : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {z w : Fin 2 → K} {a : K}
variable {G : Piece K} {ρ : H 2 K →ₐ[K] A} {σ : Polynomial K →ₐ[K] A}

open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.NodeLocal
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {D : Expansion K 11}
variable {Q : Quartics (point e)} {s : PatchIndex} {i k : Fin 2} {p t : H 2 K}
variable {E : Expansion K 1}
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.FastContacts
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
variable [CharZero K] [IsAlgClosed K]

theorem source_span (b : Atlas V) (Q : Quartics (point e)) (i : Fin 2) :
    Ideal.span (Set.range (generator V Q i)) = ⊤ := by
  apply point_span (K:=K)
  intro ψ
  obtain ⟨U,g⟩ := reaches b Q i (ψ Polynomial.X)
  refine ⟨generator V Q i U,Ideal.subset_span (Set.mem_range_self _),?_⟩
  have t : ψ = Polynomial.aeval (ψ Polynomial.X) :=
    Polynomial.algHom_ext (Polynomial.aeval_X _).symm
  exact fun k => g ((DFunLike.congr_fun t _).symm.trans k)

theorem finite_cover (b : Atlas V) (Q : Quartics (point e)) (i : Fin 2) :
    ∃ w : Finset (Polynomial K), Ideal.span (w : Set (Polynomial K)) = ⊤ ∧
      ∀ p ∈ w, ∃ U : Selected V, p = generator V Q i U ∧
        Nonempty (Identification (U.val.piece Q i)) ∧
        IsLocalization.Away p (Param (U.val.piece Q i)) := by
  obtain ⟨w,g,l⟩ := (Ideal.span_eq_top_iff_finite _).mp (source_span b Q i)
  refine ⟨w,l,fun p h => ?_⟩
  obtain ⟨U,rfl⟩ := g h
  exact ⟨U,rfl,U.val.iso Q i,principal_local _⟩

omit [CharZero K] [IsAlgClosed K] in
theorem target_cover (b : Atlas V) (Q : Quartics (point e)) (m : Member V s D E)
    (h : ¬ avoid e s z) :
    ∃ t, Avoids (avoid e s) t ∧ eval z t ≠ 0 ∧
      Ideal.span {basicMap D t (NormalBase.diagonal Q s 0),
        basicMap D t (NormalBase.diagonal Q s 1)} = ⊤ ∧
      ∀ i, Nonempty (Identification (patch D Q s t i)) := by
  have d := m.chart b
  obtain ⟨r,g,k⟩ := d.bridges.regular.choose_open h
  exact ⟨r,g,k,d.charts Q r g⟩
end
end EPI.Incidence.Coble.ParameterOpen
