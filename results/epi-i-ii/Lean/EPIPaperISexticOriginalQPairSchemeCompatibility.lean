import EPIPaperISexticOriginalQPairChartCompatibility

/-! The original three chart arrows into the actual quotient Proj agree on the actual source
overlap, by factoring through the actual target overlap. This module does not glue the global
morphism. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev literalQStandardInclusion (i : Fin 3) :
    Spec (CommRingCat.of (LiteralSexticNamedTargetChart K i)) ⟶ Proj (literalSexticQuotientPiece K) :=
  Proj.awayι (literalSexticQuotientPiece K) (literalQDen K i) (literalQDen_grade K i) Nat.zero_lt_one

abbrev literalQPairInclusion (i j : Fin 3) :
    Spec (CommRingCat.of (LiteralQPairChart K i j)) ⟶ Proj (literalSexticQuotientPiece K) :=
  Proj.awayι (literalSexticQuotientPiece K) (literalQPairDen K i j)
    (SetLike.mul_mem_graded (literalQDen_grade K i) (literalQDen_grade K j))
    (by decide : 0 < (1+1 : ℕ))

def literalQActualPairIso (i j : Fin 3) :
    pullback (literalQStandardInclusion K i) (literalQStandardInclusion K j) ≅
      Spec (CommRingCat.of (LiteralQPairChart K i j)) :=
  Proj.pullbackAwayιIso (literalSexticQuotientPiece K) (literalQDen_grade K i) Nat.zero_lt_one
    (literalQDen_grade K j) Nat.zero_lt_one
    (show literalQPairDen K i j = literalQDen K i * literalQDen K j from rfl)

theorem literalQTargetOverlapLeft_inclusion (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom (literalQuotientTargetOverlapLeft K i j)) ≫
      literalQStandardInclusion K i = literalQPairInclusion K i j :=
  Proj.SpecMap_awayMap_awayι (literalSexticQuotientPiece K) (literalQDen_grade K i)
    Nat.zero_lt_one (literalQDen_grade K j)
    (show literalQPairDen K i j = literalQDen K i * literalQDen K j from rfl)

theorem literalQTargetOverlapRight_inclusion (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom (literalQuotientTargetOverlapRight K i j)) ≫
      literalQStandardInclusion K j = literalQPairInclusion K i j :=
  Proj.SpecMap_awayMap_awayι (literalSexticQuotientPiece K) (literalQDen_grade K j)
    Nat.zero_lt_one (literalQDen_grade K i)
    (show literalQPairDen K i j = literalQDen K j * literalQDen K i from mul_comm _ _)

private theorem specCompositionEq {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {r₁ : A →+* B} {s₁ : B →+* D} {r₂ : A →+* C} {s₂ : C →+* D}
    (h : s₁.comp r₁ = s₂.comp r₂) :
    Spec.map (CommRingCat.ofHom s₁) ≫ Spec.map (CommRingCat.ofHom r₁) =
      Spec.map (CommRingCat.ofHom s₂) ≫ Spec.map (CommRingCat.ofHom r₂) :=
  (Spec.map_comp (CommRingCat.ofHom r₁) (CommRingCat.ofHom s₁)).symm.trans
    ((congrArg (fun f : A →+* D => Spec.map (CommRingCat.ofHom f)) h).trans
      (Spec.map_comp (CommRingCat.ofHom r₂) (CommRingCat.ofHom s₂)))

theorem literalSourceChartToQOverlap_left (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom (literalSourceOverlapLeft K i j)) ≫
      literalSexticSourceChartToQuotientProj K i =
    Spec.map (CommRingCat.ofHom (literalQuotientPairPullback K i j)) ≫
      literalQPairInclusion K i j := by
  let s := Spec.map (CommRingCat.ofHom (literalSourceOverlapLeft K i j))
  let g := Spec.map (CommRingCat.ofHom (literalSexticQuotientChartPullback K i))
  let v := Spec.map (CommRingCat.ofHom (literalQuotientPairPullback K i j))
  let t := Spec.map (CommRingCat.ofHom (literalQuotientTargetOverlapLeft K i j))
  let k := literalQStandardInclusion K i
  change s ≫ (g ≫ k) = v ≫ literalQPairInclusion K i j
  calc
    _ = (s ≫ g) ≫ k := (Category.assoc s g k).symm
    _ = (v ≫ t) ≫ k :=
      congrArg (fun a => a ≫ k) (specCompositionEq (literalQuotientPairPullback_left K i j).symm)
    _ = v ≫ (t ≫ k) := Category.assoc v t k
    _ = _ := congrArg (fun a => v ≫ a) (literalQTargetOverlapLeft_inclusion K i j)

theorem literalSourceChartToQOverlap_right (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom (literalSourceOverlapRight K i j)) ≫
      literalSexticSourceChartToQuotientProj K j =
    Spec.map (CommRingCat.ofHom (literalQuotientPairPullback K i j)) ≫
      literalQPairInclusion K i j := by
  let s := Spec.map (CommRingCat.ofHom (literalSourceOverlapRight K i j))
  let g := Spec.map (CommRingCat.ofHom (literalSexticQuotientChartPullback K j))
  let v := Spec.map (CommRingCat.ofHom (literalQuotientPairPullback K i j))
  let t := Spec.map (CommRingCat.ofHom (literalQuotientTargetOverlapRight K i j))
  let k := literalQStandardInclusion K j
  change s ≫ (g ≫ k) = v ≫ literalQPairInclusion K i j
  calc
    _ = (s ≫ g) ≫ k := (Category.assoc s g k).symm
    _ = (v ≫ t) ≫ k :=
      congrArg (fun a => a ≫ k) (specCompositionEq (literalQuotientPairPullback_right K i j).symm)
    _ = v ≫ (t ≫ k) := Category.assoc v t k
    _ = _ := congrArg (fun a => v ≫ a) (literalQTargetOverlapRight_inclusion K i j)

theorem literalSexticSourceChartsToQuotient_compatible (i j : Fin 3) :
    pullback.fst (literalSourceChartInclusion K i) (literalSourceChartInclusion K j) ≫
      literalSexticSourceChartToQuotientProj K i =
    pullback.snd (literalSourceChartInclusion K i) (literalSourceChartInclusion K j) ≫
      literalSexticSourceChartToQuotientProj K j := by
  apply (cancel_epi (literalSourceOverlapIso K i j).inv).mp
  rw [← Category.assoc, ← Category.assoc,
    literalSourceOverlapIso_inv_fst, literalSourceOverlapIso_inv_snd]
  exact (literalSourceChartToQOverlap_left K i j).trans (literalSourceChartToQOverlap_right K i j).symm

end EPIPaperISexticProj
