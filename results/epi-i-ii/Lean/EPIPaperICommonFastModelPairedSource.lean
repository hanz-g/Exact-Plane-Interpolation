import EPIPaperICommonFastModelPaired

/-! I, §7.1. Transport of the paired intersections through a closed embedding of the source. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.1. Transport the two schematic cuts and the cover through an ambient closed immersion. -/
variable {R D : Scheme.{u}} (v : X ⟶ D) [IsClosedImmersion v]

omit [IsClosedImmersion v] in
theorem ker_below (l : Y ⟶ X) : v.ker ≤ (l ≫ v).ker := by
  rw [le_ker_iff_comap_eq_bot,comap_comp,(v.ker.le_ker_iff_comap_eq_bot v).mp le_rfl,comap_bot]

theorem cut_in_source {r : R ⟶ X} {l : Y ⟶ X} {p q : S ⟶ R}
    (e : (r ≫ v).ker ⊔ (l ≫ v).ker = (p ≫ r ≫ v).ker ⊓ (q ≫ r ≫ v).ker) :
    r.ker ⊔ l.ker = (p ≫ r).ker ⊓ (q ≫ r).ker := by
  rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion r v,
    ← Scheme.Hom.comap_ker_comp_of_isClosedImmersion l v,← comap_sup,e,
    ← Category.assoc p,← Category.assoc q,
    same_intersection v _ _ (ker_below v _) (ker_below v _),
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion,Scheme.Hom.comap_ker_comp_of_isClosedImmersion]

theorem cover_in_source {r : R ⟶ X} {a : Y ⟶ X} {b : C ⟶ X}
    (e : v.ker = (r ≫ v).ker ⊓ ((a ≫ v).ker ⊓ (b ≫ v).ker))
    (s : (a ≫ v).ker ⊔ (b ≫ v).ker = ⊤) :
    r.ker ⊓ (a.ker ⊓ b.ker) = ⊥ ∧ a.ker ⊔ b.ker = ⊤ := by
  have h := (v.ker.le_ker_iff_comap_eq_bot v).mp le_rfl
  have m : ((r ≫ v).ker ⊓ ((a ≫ v).ker ⊓ (b ≫ v).ker)).comap v = ⊥ := by rw [← e,h]
  rw [same_intersection v _ _ (ker_below v _) (le_inf (ker_below v _) (ker_below v _)),
    same_intersection v _ _ (ker_below v _) (ker_below v _),
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion,Scheme.Hom.comap_ker_comp_of_isClosedImmersion,
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion] at m
  refine ⟨m,?_⟩
  rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion a v,
    ← Scheme.Hom.comap_ker_comp_of_isClosedImmersion b v,← comap_sup,s,comap_top]
end

section
/-! I, §7.1. Pairing the points of contact with two disjoint trees on a common affine chart. -/
variable {R D : Scheme.{u}} [D.Over (Spec (.of K))]

theorem pair_trees {B I J : D.IdealSheafData}
    (f : B.subscheme ⟶ Z) (r : R ⟶ B.subscheme) [IsClosedImmersion r]
    {ρ : R ⟶ Spec (.of K)} (w : r ≫ B.subschemeι ≫ D ↘ Spec (.of K) = ρ)
    (c : B = (r ≫ B.subschemeι).ker ⊓ (I ⊓ J)) (d : I ⊔ J = ⊤)
    (T : Tree K I) (U : Tree K J)
    (q : Fin 4 → (Spec (.of K) ⟶ R)) (s : ∀ i, q i ≫ ρ = 𝟙 _)
    (m : Pairwise (fun i j => (q i).ker ⊔ (q j).ker = ⊤))
    (a : (r ≫ B.subschemeι).ker ⊔ I =
      (q 0 ≫ r ≫ B.subschemeι).ker ⊓ (q 1 ≫ r ≫ B.subschemeι).ker)
    (b : (r ≫ B.subschemeι).ker ⊔ J =
      (q 2 ≫ r ≫ B.subschemeι).ker ⊓ (q 3 ≫ r ≫ B.subschemeι).ker)
    {V : Z.Opens} (v : IsAffineOpen V)
    (y : ∀ {Y : Scheme.{u}} (l : Y ⟶ B.subscheme),
      I ⊓ J ≤ (l ≫ B.subschemeι).ker → ∀ x, f (l x) ∈ V) :
    ∃ z : Paired f (B.subschemeι ≫ D ↘ Spec (.of K)) ρ, z.root = r ∧ z.ends = q := by
  have e : B ≤ I ⊓ J := c.le.trans inf_le_right
  let i := inclusion (e.trans inf_le_left)
  let j := inclusion (e.trans inf_le_right)
  have h : i ≫ B.subschemeι = I.subschemeι := inclusion_subschemeι _
  have k : j ≫ B.subschemeι = J.subschemeι := inclusion_subschemeι _
  have hi : (i ≫ B.subschemeι).ker = I := by rw [h,ker_subschemeι]
  have hj : (j ≫ B.subschemeι).ker = J := by rw [k,ker_subschemeι]
  obtain ⟨c₀,d₀⟩ := cover_in_source B.subschemeι (r:=r) (a:=i) (b:=j)
    (by rw [ker_subschemeι,hi,hj];exact c) (by rw [hi,hj,d])
  refine ⟨⟨r,inferInstance,w,q,s,m,_,_,i,j,inferInstance,inferInstance,c₀,d₀,?_,?_⟩,rfl,rfl⟩
  · refine loop_of_chart (cut_in_source B.subschemeι (by rw [hi];exact a))
      (by rw [w,s]) (by rw [w,s]) ?_ v (y i (by rw [hi];exact inf_le_left))
    rw [← Category.assoc,h]
    exact T.functions
  refine loop_of_chart (cut_in_source B.subschemeι (by rw [hj];exact b))
    (by rw [w,s]) (by rw [w,s]) ?_ v (y j (by rw [hj];exact inf_le_right))
  rw [← Category.assoc,k]
  exact U.functions
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
