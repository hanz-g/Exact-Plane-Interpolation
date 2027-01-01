import EPIPaperISexticOriginalCobleDVRSecondActualWNamedHZeroEdgeEquations
import EPIPaperICobleActualWNamedHZeroLaurentMonomials

/-! Each bounded monomial extends to an actual original global section
of the same named W line: the four physical sections have reciprocal
exponents, their edge overlaps agree, and the true rectangular cover
glues them on W itself. No model swap and no extending Hom. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperI.CobleSecondBlowupChart OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev C₀ (p : Cell.{u}) := C K (v K) (z K) p
private abbrev M (h q : ℕ) := originalCobleWNamedBidegreeLine K (v K) (z K) h q
private abbrev c (i j : Fin 2) : Cell.{u} := (⟨i⟩,⟨j⟩)
private abbrev P (h q a b : ℕ) (p : Cell.{u}) : (K[X])[X] :=
  actualWNamedMonomial K (if p.1.down=1 then a else h-a) (if p.2.down=0 then b else q-b)
private abbrev s (h q a b : ℕ) (p : Cell.{u}) : Γ(M K h q,C₀ K p) :=
  originalActualWNamedPolynomialSection K h q p (P K h q a b p)

private theorem restrict_from_actual_overlap {X : Scheme.{u}} (N : X.Modules)
    {U V T : X.Opens} (hU : T≤U) (hV : T≤V)
    (x : Γ(N,U)) (y : Γ(N,V))
    (he : N.presheaf.map (homOfLE (inf_le_left : U⊓V≤U)).op x=
      N.presheaf.map (homOfLE (inf_le_right : U⊓V≤V)).op y) :
    N.presheaf.map (homOfLE hU).op x=N.presheaf.map (homOfLE hV).op y := by
  let k := homOfLE (le_inf hU hV)
  let f := homOfLE (inf_le_left : U⊓V≤U)
  let g := homOfLE (inf_le_right : U⊓V≤V)
  have hf : k≫f=homOfLE hU := Subsingleton.elim _ _
  have hg : k≫g=homOfLE hV := Subsingleton.elim _ _
  have h1 := (ConcreteCategory.congr_hom (N.presheaf.map_comp f.op k.op) x).symm.trans
    (congrArg (fun j : T ⟶ U => N.presheaf.map j.op x) hf)
  have h2 := (ConcreteCategory.congr_hom (N.presheaf.map_comp g.op k.op) y).symm.trans
    (congrArg (fun j : T ⟶ V => N.presheaf.map j.op y) hg)
  exact h1.symm.trans ((congrArg (N.presheaf.map k.op).hom he).trans h2)

private theorem monomial_horizontal_edge (h q a b : ℕ) (ha : a≤h) (j : Fin 2) :
    let U := C₀ K (c 1 j)⊓C₀ K (c 0 j)
    (M K h q).presheaf.map (homOfLE (show U≤C₀ K (c 1 j) from inf_le_left)).op (s K h q a b (c 1 j))=
      (M K h q).presheaf.map (homOfLE (show U≤C₀ K (c 0 j) from inf_le_right)).op (s K h q a b (c 0 j)) := by
  let b' := if j=0 then b else q-b
  have hp : P K h q a b (c 1 j)=actualWNamedMonomial K a b' := by
    simp [P,b']
  have hq : P K h q a b (c 0 j)=actualWNamedMonomial K (h-a) b' := by
    simp [P,b']
  have hL : standardBinaryProductHorizontalLaurentMap K false (P K h q a b (c 1 j))=
      standardBinaryProductHorizontalLaurentMap K true (P K h q a b (c 0 j))*Polynomial.C (LaurentPolynomial.T (h:ℤ)) := by
    rw [hp,hq]
    exact actual_W_named_horizontal_monomial_match K h a b' ha
  exact (original_actual_W_named_polynomial_horizontal_agree_iff K h q 1 j
    (P K h q a b (c 1 j)) (P K h q a b (c 0 j))).mpr hL

private theorem monomial_vertical_edge (h q a b : ℕ) (hb : b≤q) (i : Fin 2) :
    let U := C₀ K (c i 0)⊓C₀ K (c i 1)
    (M K h q).presheaf.map (homOfLE (show U≤C₀ K (c i 0) from inf_le_left)).op (s K h q a b (c i 0))=
      (M K h q).presheaf.map (homOfLE (show U≤C₀ K (c i 1) from inf_le_right)).op (s K h q a b (c i 1)) := by
  let a' := if i=1 then a else h-a
  have hp : P K h q a b (c i 0)=actualWNamedMonomial K a' b := by
    simp [P,a']
  have hq : P K h q a b (c i 1)=actualWNamedMonomial K a' (q-b) := by
    simp [P,a']
  have hL : standardBinaryProductVerticalLaurentMap K false (P K h q a b (c i 0))=
      standardBinaryProductVerticalLaurentMap K true (P K h q a b (c i 1))*LaurentPolynomial.T (q:ℤ) := by
    rw [hp,hq]
    exact actual_W_named_vertical_monomial_match K q a' b hb
  exact (original_actual_W_named_polynomial_vertical_agree_iff K h q i 0
    (P K h q a b (c i 0)) (P K h q a b (c i 1))).mpr hL

private theorem monomial_horizontal_on_smaller (h q a b : ℕ) (ha : a≤h) (i k j : Fin 2)
    (T : (W₀ K).Opens) (hi : T≤C₀ K (c i j)) (hk : T≤C₀ K (c k j)) :
    (M K h q).presheaf.map (homOfLE hi).op (s K h q a b (c i j))=
      (M K h q).presheaf.map (homOfLE hk).op (s K h q a b (c k j)) := by
  fin_cases i <;> fin_cases k
  · rfl
  · exact (restrict_from_actual_overlap (M K h q) hk hi _ _ (monomial_horizontal_edge K h q a b ha j)).symm
  · exact restrict_from_actual_overlap (M K h q) hi hk _ _ (monomial_horizontal_edge K h q a b ha j)
  · rfl

private theorem monomial_vertical_on_smaller (h q a b : ℕ) (hb : b≤q) (i j l : Fin 2)
    (T : (W₀ K).Opens) (hj : T≤C₀ K (c i j)) (hl : T≤C₀ K (c i l)) :
    (M K h q).presheaf.map (homOfLE hj).op (s K h q a b (c i j))=
      (M K h q).presheaf.map (homOfLE hl).op (s K h q a b (c i l)) := by
  fin_cases j <;> fin_cases l
  · rfl
  · exact restrict_from_actual_overlap (M K h q) hj hl _ _ (monomial_vertical_edge K h q a b hb i)
  · exact (restrict_from_actual_overlap (M K h q) hl hj _ _ (monomial_vertical_edge K h q a b hb i)).symm
  · rfl

theorem original_actual_W_named_monomial_all_cell_glue (h q a b : ℕ) (ha : a≤h) (hb : b≤q) :
    ∃ t : Γ(M K h q,⊤), ∀ p : Cell.{u},
      (M K h q).presheaf.map (C₀ K p).leTop.op t=s K h q a b p := by
  let G : TopCat.Sheaf AddCommGrpCat (TopCat.of (W₀ K)) := ⟨(M K h q).presheaf,(M K h q).isSheaf⟩
  obtain ⟨t,ht,_⟩ := G.existsUnique_gluing' (C₀ K) ⊤ (fun p => (C₀ K p).leTop)
    (lift_cover K (v K) (z K)).ge (s K h q a b) (fun p p' => by
      rcases p with ⟨⟨i⟩,⟨j⟩⟩
      rcases p' with ⟨⟨k⟩,⟨l⟩⟩
      let T := C₀ K (c i j)⊓C₀ K (c k l)
      have hm : T≤C₀ K (c i l) := mixed K (v K) (z K) ⟨i⟩ ⟨k⟩ ⟨j⟩ ⟨l⟩
      exact (monomial_vertical_on_smaller K h q a b hb i j l T inf_le_left hm).trans
        (monomial_horizontal_on_smaller K h q a b ha i k l T hm inf_le_right))
  exact ⟨t,ht⟩

theorem original_actual_W_named_monomial_global_section (h q a b : ℕ) (ha : a≤h) (hb : b≤q) :
    ∃ t : Γ(M K h q,⊤),
      originalActualWNamedHZeroCellCoordinate K h q (c 1 0) t=actualWNamedMonomial K a b := by
  obtain ⟨t,ht⟩ := original_actual_W_named_monomial_all_cell_glue K h q a b ha hb
  exact ⟨t,(original_actual_W_named_HZero_coordinate_of_restricted_polynomial K h q (c 1 0) t
    (P K h q a b (c 1 0)) (ht (c 1 0))).trans (by simp [P])⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
