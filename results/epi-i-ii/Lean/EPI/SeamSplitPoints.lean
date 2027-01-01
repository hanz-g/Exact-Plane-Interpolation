import EPI.SeamSplitField

/-! Closed points detect units on a finite type algebra, and detect zero on its reduction. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open MvPolynomial Bridge
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {n m : ℕ}
variable {P Q : Matrix2 K} {F G : Bin K} {e : FieldOfDefinition →+* K}
variable {v : Fin (11+1) → K} {f : Fin 11 → K} {c d : K}

variable [IsAlgClosed K] [Algebra K A] [Algebra.FiniteType K A]

theorem point_of_maximal (K : Type*) [Field K] [IsAlgClosed K] [Algebra K A]
    [Algebra.FiniteType K A] (I : Ideal A) (h : I.IsMaximal) :
    ∃ ψ : A →ₐ[K] K, ∀ a, ψ a = 0 ↔ a ∈ I := by
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  let φ : (A ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ K I),fun a => ?_⟩
  change φ.toRingHom (Ideal.Quotient.mk I a) = 0 ↔ _
  rw [map_eq_zero_iff _ φ.injective,Ideal.Quotient.eq_zero_iff_mem]

theorem point_span {I : Ideal A} (t : ∀ ψ : A →ₐ[K] K, ∃ a ∈ I, ψ a ≠ 0) : I = ⊤ := by
  by_contra h
  obtain ⟨m,p,l⟩ := Ideal.exists_le_maximal I h
  obtain ⟨ψ,w⟩ := point_of_maximal K m p
  obtain ⟨a,k,n⟩ := t ψ
  exact n ((w _).mpr (l k))

theorem point_unit {x : A} (t : ∀ ψ : A →ₐ[K] K, IsUnit (ψ x)) : IsUnit x :=
  Ideal.span_singleton_eq_top.mp (point_span (K:=K) fun ψ =>
    ⟨x,Ideal.subset_span (Set.mem_singleton _),(t ψ).ne_zero⟩)

theorem point_zero [IsReduced A] {x : A} (t : ∀ ψ : A →ₐ[K] K, ψ x = 0) : x = 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A:=K)
  rw [← Ideal.mem_bot,← Ideal.radical_bot_of_isReduced,Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  rintro I ⟨_,p⟩
  obtain ⟨ψ,w⟩ := point_of_maximal K I p
  exact (w x).mp (t ψ)
end
end EPI.Incidence.Coble.SplitSections
