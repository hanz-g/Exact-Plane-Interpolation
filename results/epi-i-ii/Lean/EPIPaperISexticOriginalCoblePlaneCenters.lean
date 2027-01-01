import EPIPaperISexticOriginalY0MarkedClosed
import EPIPaperISexticOriginalQuotientPlaneClosed

/-! The actual old-plane marks for the Coble specialization: the original
ten E₀-labelled Y₀ points transported through the original closed immersion
Q → P². Both marked chart coordinates are taken in the original residue. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open CategoryTheory AlgebraicGeometry TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleMarkedPlanePoint (i : ActualE0PairIndex) : Proj (planeGrade K) :=
  literalSexticOriginalQuotientToPlane K (originalY0MarkedPoint K i)

theorem originalCobleMarkedPlanePoint_isClosed (i : ActualE0PairIndex) :
    IsClosed ({originalCobleMarkedPlanePoint K i} : Set (Proj (planeGrade K))) := by
  let j := literalSexticOriginalQuotientToPlane K
  let _ : IsClosedImmersion j := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  have hi := j.isClosedEmbedding.isClosedMap _ (originalY0MarkedPoint_isClosed K i)
  change IsClosed ({j (originalY0MarkedPoint K i)} : Set (Proj (planeGrade K)))
  simpa only [Set.image_singleton] using hi

theorem originalCobleMarkedPlaneSet_isClosed :
    IsClosed (Set.range (originalCobleMarkedPlanePoint K)) := by
  have he : Set.range (originalCobleMarkedPlanePoint K) =
      ⋃ i : ActualE0PairIndex, ({originalCobleMarkedPlanePoint K i} : Set (Proj (planeGrade K))) := by
    ext x
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, hi.symm⟩
  rw [he]
  exact isClosed_iUnion_of_finite (originalCobleMarkedPlanePoint_isClosed K)

def originalCobleMarkedPlaneComplement : (Proj (planeGrade K)).Opens :=
  ⟨(Set.range (originalCobleMarkedPlanePoint K))ᶜ, (originalCobleMarkedPlaneSet_isClosed K).isOpen_compl⟩

theorem originalCobleMarkedPlaneComplement_mem (x : Proj (planeGrade K)) :
    x ∈ originalCobleMarkedPlaneComplement K ↔
      ∀ i, x ≠ literalSexticOriginalQuotientToPlane K (originalY0MarkedPoint K i) := by
  change x ∉ Set.range (originalCobleMarkedPlanePoint K) ↔ _
  exact Iff.intro
    (fun h i he => h ⟨i,he.symm⟩)
    (fun h ⟨i,he⟩ => h i he.symm)

def originalCobleMarkedPlaneChartRead (i : ActualE0PairIndex) : Tgt0 K →+* K :=
  (originalY0MarkedAffineRead K i).comp
    (((literalY0AffineImageToNamedChart K).symm.toRingHom).comp (literalY0GradedAway K))

def originalCobleMarkedPlaneCoordinate (i : ActualE0PairIndex) (j : Fin 2) : K :=
  originalY0MarkedAffineRead K i (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X j))

theorem originalCobleMarkedPlaneChartRead_coordinate (i : ActualE0PairIndex) (j : Fin 2) :
    originalCobleMarkedPlaneChartRead K i (planeRatio K j.succ) =
      originalCobleMarkedPlaneCoordinate K i j := by
  change originalY0MarkedAffineRead K i
      ((literalY0AffineImageToNamedChart K).symm (literalY0GradedAway K (planeRatio K j.succ))) =
    originalY0MarkedAffineRead K i (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X j))
  let x : AffineImageRing K := Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X j)
  let z : Tgt0 K := planeRatio K j.succ
  let e := literalY0AffineImageToNamedChart K
  have h : e x = literalY0GradedAway K z :=
    literalY0NamedChartValue_injective K
      ((literalY0AffineImageToNamedChart_coordinate K j).trans
        (literalY0GradedAway_value K z).symm)
  have hsym : e.symm (literalY0GradedAway K z) = x :=
    (congrArg (fun q : LiteralY0NamedChart K => e.symm q) h.symm).trans
      (e.symm_apply_apply x)
  exact congrArg (fun q : AffineImageRing K => originalY0MarkedAffineRead K i q) hsym

theorem originalCobleMarkedPlaneChartRead_arrow (i : ActualE0PairIndex) :
    originalY0MarkedFieldPoint K i ≫ literalSexticOriginalQuotientToPlane K =
      Spec.map (CommRingCat.ofHom (originalCobleMarkedPlaneChartRead K i)) ≫
        Proj.awayι (planeGrade K) (planeY K 0) (planeY_grade K 0) Nat.zero_lt_one := by
  let a := Spec.map (CommRingCat.ofHom (originalY0MarkedAffineRead K i))
  let b := Spec.map (CommRingCat.ofHom (literalY0AffineImageToNamedChart K).symm.toRingHom)
  let c := Spec.map (CommRingCat.ofHom (literalY0GradedAway K))
  let q := Proj.awayι (literalSexticQuotientPiece K)
    (literalSexticGradedQuotientHom K (planeY K 0))
    ((literalSexticGradedQuotientHom K).map_mem (planeY_grade K 0)) Nat.zero_lt_one
  let e := literalSexticOriginalQuotientToPlane K
  let p := Proj.awayι (planeGrade K) (planeY K 0) (planeY_grade K 0) Nat.zero_lt_one
  let o := (literalSexticQuotientY0Open K).ι
  let v := (literalSexticQuotientY0Native K).inv
  have hv : v ≫ o = q := rfl
  have hq : q ≫ e = c ≫ p := literalSexticQuotientY0Away_over_plane K
  have hY : originalY0SpecInclusion K = b ≫ q := by
    calc
      _ = (literalSexticQuotientY0ChartIso K).inv ≫ o := rfl
      _ = (b ≫ v) ≫ o :=
        congrArg (fun t => t ≫ o) (literalSexticQuotientY0ChartIso_inv K)
      _ = b ≫ (v ≫ o) := Category.assoc _ _ _
      _ = _ := congrArg (fun t => b ≫ t) hv
  have habc : a ≫ b ≫ c = Spec.map (CommRingCat.ofHom (originalCobleMarkedPlaneChartRead K i)) := by
    dsimp only [a, b, c, originalCobleMarkedPlaneChartRead]
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg (fun f : CommRingCat.of (Tgt0 K) ⟶ CommRingCat.of K => Spec.map f)
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun _ => rfl)
  change (a ≫ originalY0SpecInclusion K) ≫ e = _
  calc
    _ = a ≫ originalY0SpecInclusion K ≫ e := Category.assoc _ _ _
    _ = a ≫ (b ≫ q) ≫ e := congrArg (fun t => a ≫ t ≫ e) hY
    _ = a ≫ b ≫ (q ≫ e) := congrArg (fun t => a ≫ t) (Category.assoc b q e)
    _ = a ≫ b ≫ (c ≫ p) := congrArg (fun t => a ≫ b ≫ t) hq
    _ = (a ≫ b ≫ c) ≫ p := (congrArg (fun t => a ≫ t) (Category.assoc b c p).symm).trans
      (Category.assoc a (b ≫ c) p).symm
    _ = _ := congrArg (fun t => t ≫ p) habc

end EPIPaperISexticProj.E0AlgebraicSpecialization
