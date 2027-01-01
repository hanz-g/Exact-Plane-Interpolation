import TauCeti.RingTheory.ReesAlgebra.Grading
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The exact two named degree-one pivots cover the native marked graph
Rees scheme. Their overlap is the actual affine product basic open. -/
namespace BiranII.SecondGraphNativeTwoOpenCover
open AlgebraicGeometry HomogeneousLocalization
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R]

theorem native_graph_named_pivots_cover
    (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) :
    Proj.basicOpen (reesAlgebra.grade J) (reesAlgebra.monomialDegreeOne ha) ⊔
      Proj.basicOpen (reesAlgebra.grade J) (reesAlgebra.monomialDegreeOne hb) = ⊤ := by
  let s (i : Bool) : R := cond i a b
  have hs : Set.range s = ({a,b} : Set R) := by
    ext z
    constructor
    · rintro ⟨(_ | _), rfl⟩ <;> simp [s]
    · intro hz
      have hmem : z = a ∨ z = b := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz
      rcases hmem with h | h
      · exact ⟨true, h.symm⟩
      · exact ⟨false, h.symm⟩
  have hSp : Ideal.span (Set.range s) = J := by rw [hs, hJ]
  let d (i : Bool) : reesAlgebra J :=
    reesAlgebra.monomialDegreeOne (hSp ▸ Ideal.subset_span ⟨i, rfl⟩ : s i ∈ J)
  have htop : (⨆ i : Bool, Proj.basicOpen (reesAlgebra.grade J) (d i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (reesAlgebra.grade J) d
      (reesAlgebra.irrelevant_eq_span_monomialDegreeOne hSp).le
  rw [iSup_bool_eq] at htop
  exact htop

theorem native_graph_named_pivots_affine
    (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J) :
    let G := reesAlgebra.grade J
    let f := reesAlgebra.monomialDegreeOne ha
    let g := reesAlgebra.monomialDegreeOne hb
    let U := Proj.basicOpen G f
    let V := Proj.basicOpen G g
    IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen (U ⊓ V) := by
  intro G f g U V
  let hf : f ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade ha
  let hg : g ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade hb
  refine ⟨Proj.isAffineOpen_basicOpen G f hf Nat.one_pos,
    Proj.isAffineOpen_basicOpen G g hg Nat.one_pos, ?_⟩
  have hfg : f * g ∈ G (1+1) := SetLike.mul_mem_graded hf hg
  change IsAffineOpen (Proj.basicOpen G f ⊓ Proj.basicOpen G g)
  rw [← Proj.basicOpen_mul]
  exact Proj.isAffineOpen_basicOpen G (f*g) hfg (by decide)

end BiranII.SecondGraphNativeTwoOpenCover
