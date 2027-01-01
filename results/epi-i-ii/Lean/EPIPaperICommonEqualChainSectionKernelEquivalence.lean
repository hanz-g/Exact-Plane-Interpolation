import EPIPaperICommonLineCoverGlobalEquivalence
import EPIPaperICommonEqualChainNormalizedKernel

/-! I, §7.4 and §8.1. The sheaf with the specified diagonal transitions has exactly the Taylor source and the marked subspace is linearly isomorphic to the stated kernel. -/

namespace EPI.FastChain.EqualRay
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag)
open LineCover EPI.Moment
open scoped AlgebraicGeometry
universe u v
variable {Y : Scheme.{u}} {U O : Y.Opens} {M : Y.Modules}
  {K : Type u} [Field K] [Y.Over (Spec (.of K))] {d n : ℕ}
  {t : EPI.Moment.Rotation.Model d n} {b : Fin 3 → K} {E : ℤ}
attribute [local instance] openAlgebra

section
/-! The normalized twist may have negative summands. Its whole sheaf of sections on two charts realizes the source of the Taylor map. -/
variable {A : AffineFrame K (Fin t.a) M U} {B : AffineFrame K (Fin t.a) M O}

def orderDegree (t : EPI.Moment.Rotation.Model d n) (E : ℤ) (i : Fin t.a) : ℤ :=
  E + Line.total t.P i.val + t.R i.val

def sourceEquiv (h : Diagonal A B (orderDegree t E)) :
    Γ(M,⊤) ≃ₗ[K] Line.Source K t.a E (Line.total t.P) t.R :=
  h.sections (fun i => (E+1+Line.total t.P i.val + t.R i.val).toNat)
    (by intro i;unfold orderDegree;omega)

def coefficients (A : AffineFrame K (Fin t.a) M U) (b : Fin 3 → K)
    (s : Γ(M,⊤)) : ℕ → Polynomial K :=
  extendColumns (t:=t) fun i => Line.clear t.a t.P b i.val * A.read s i

theorem coefficients_at (s : Γ(M,⊤)) (i : Fin t.a) :
    coefficients (t:=t) A b s i = Line.clear t.a t.P b i.val * A.read s i :=
  extendColumns_at (t:=t) (fun j => Line.clear t.a t.P b j.val * A.read s j) i

theorem source_column (h : Diagonal A B (orderDegree t E)) (s : Γ(M,⊤))
    (i : ℕ) (hi : i < t.a) :
    Line.column t.a E (Line.total t.P) t.R (Line.clear t.a t.P b) i (sourceEquiv h s) =
    coefficients (t:=t) A b s i := by
  rw [Line.column_eq _ hi]
  exact (coefficients_at (t:=t) (A:=A) (b:=b) s ⟨i,hi⟩).symm

theorem section_cleared (h : Diagonal A B (orderDegree t E)) (s : Γ(M,⊤)) :
    Cleared t b E (coefficients (t:=t) A b s) := by
  intro i
  exact ⟨sourceEquiv h s i,(coefficients_at (t:=t) (A:=A) (b:=b) s i).symm⟩
end

section
/-! Identify the transformed equations on actual global sections term by term. This calculation itself is independent of disjointness of the three finite points. -/
variable {A : AffineFrame K (Fin t.a) M U} {B : AffineFrame K (Fin t.a) M O}
variable (h : Diagonal A B (orderDegree t E))

def sectionJets (h : Diagonal A B (orderDegree t E)) (b : Fin 3 → K) :
    Submodule K Γ(M,⊤) :=
  (Space t b E).comap (sourceEquiv h).toLinearMap

open Polynomial in
theorem sectionJets_iff (s : Γ(M,⊤)) :
    s ∈ sectionJets h b ↔ Marked t (coefficients (t:=t) A b s) := by
  change sourceEquiv h s ∈ Space t b E ↔ _
  constructor
  · intro e
    apply read_marked (v₀:=⟨sourceEquiv h s,e⟩)
    intro i
    exact source_column (b:=b) h s i i.isLt
  · intro e
    rw [Space,LinearMap.mem_ker]
    funext j a
    rw [EPI.Moment.Rotation.Model.jets,Line.taylorJets,Line.oriented_apply]
    have v := X_pow_dvd_iff.mp (e j j.isLt) a a.isLt
    change _ = (0:K)
    rw [← v,translated,← lcoeff_apply,_root_.map_sum,functional]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [source_column h s _ (Finset.mem_range.mp hi),_root_.map_smul,smul_eq_mul,lcoeff_apply]
    rfl
end

section
/-! The linear equivalence on the entire marked subspace, including rows with empty jet targets. -/
variable {A : AffineFrame K (Fin t.a) M U} {B : AffineFrame K (Fin t.a) M O}
variable (h : Diagonal A B (orderDegree t E))

def sectionKernel (h : Diagonal A B (orderDegree t E)) (b : Fin 3 → K) :
    sectionJets h b ≃ₗ[K] Space t b E :=
  LinearEquiv.ofBijective ((sourceEquiv h).toLinearMap.submoduleComap (Space t b E)) (by
    constructor
    · intro s t w
      have e := congrArg Subtype.val w
      exact Subtype.ext ((sourceEquiv h).injective e)
    · exact LinearMap.submoduleComap_surjective_of_surjective _ _ (sourceEquiv h).surjective)

theorem sectionKernel_apply (s : sectionJets h b) (i : Fin t.a) :
    read t b E i (sectionKernel h b s) = coefficients (t:=t) A b s.val i :=
  source_column (b:=b) h _ _ i.isLt

theorem sectionJets_dim : Module.finrank K (sectionJets h b) = Module.finrank K (Space t b E) :=
  (sectionKernel h b).finrank_eq
end

section
/-! Restrict the actual sheaf to any branch at the mark. Only the third infinitesimal direction enters the equation. -/
variable {A : AffineFrame K (Fin t.a) M U} {B : AffineFrame K (Fin t.a) M O}
variable (h : Diagonal A B (orderDegree t E))
variable {R : Type v} [CommRing R] [IsDomain R] {V : ModuleCat.{v} R}
    {P D : Module.Basis Bool R V} {φ : Polynomial K →+* R} {c : Rˣ}

theorem section_flag_iff (s : Γ(M,⊤)) {y : Fin (t.r.n+1) → R}
    (hx : φ Polynomial.X ≠ 0) (hu : ¬ IsUnit (φ Polynomial.X))
    (v : write P t.r.n (fun j => (c:R) * φ (coefficients (t:=t) A b s j)) = write D t.r.n y)
    (hd : D.repr (P true - P false) true ∈ Ideal.span {φ Polynomial.X} ^ 3) :
    s ∈ sectionJets h b ↔ y ∈ flag (Ideal.span {φ Polynomial.X}) (weight t) t.r.n := by
  rw [sectionJets_iff,mark_iff hx hu v hd]

include h in
theorem section_branches (S : Subdivision t) (hb : ∀ i, b i ≠ 0) (s : Γ(M,⊤)) :
    Branches.{u} S b E (coefficients (t:=t) A b s) :=
  ((section_cleared (b:=b) h s).poles hb).branches S
end

end
end EPI.FastChain.EqualRay
