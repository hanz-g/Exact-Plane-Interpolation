import EPIPaperICommonSymmetricFreeKernelOnLine
import EPIPaperICommonPullbackSections
import EPIPaperIActualSignedMarkedLineBaseChange

/-! The actual pole relation on twisted sections and its variation with the extension -/

/-! A square system can be solved on the kernel of the fixed observation alone -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Scheme.Modules IsLocalRing
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry Polynomial
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
open Hartogs
attribute [local instance] Hartogs.over openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
open Filter
variable {ι : Type v}

variable {A B C D : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module K A] [Module K B] [Module K C] [Module K D]
open Module


theorem iso_on_kernel [Module.Finite K A] [Module.Finite K B] [Module.Finite K C]
    (a : A →ₗ[K] C) (j : A →ₗ[K] B)
    (d : finrank K C + finrank K B ≤ finrank K A)
    (h : ∀ x : A, a x = 0 → j x = 0 → x = 0) :
    Function.Bijective (a.comp (LinearMap.ker j).subtype) := by
  let f := a.comp (LinearMap.ker j).subtype
  have i : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x t
    exact Subtype.ext (h x t x.property)
  have n := j.finrank_range_add_finrank_ker
  have u := Submodule.finrank_le (LinearMap.range j)
  have v := LinearMap.finrank_le_finrank_of_injective i
  exact ⟨i,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp i⟩

variable [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
  (L N : InvertibleSheaf X)
theorem cover_with_observation [Module.Finite K A] [Module.Finite K B] [Module.Finite K C]
    (a b : A →ₗ[K] C) (j : A →ₗ[K] B)
    (l : A →ₗ[K] Γ(L.obj,⊤)) (r : A →ₗ[K] Γ(N.obj,⊤))
    (d : finrank K C + finrank K B ≤ finrank K A)
    (i : ∀ x : A, a x = 0 → j x = 0 → x = 0)
    (v : A) (h : a v = 0)
    (g : ∀ x : X, x ∈ L.obj.nonvanishingLocus (l v) ∨ x ∈ N.obj.nonvanishingLocus (r v)) :
    ∀ᶠ t : K in cofinite,
      (∀ x : A, (a + t • b) x = 0 → j x = 0 → x = 0) ∧
      ∃ z : A, (a + t • b) z = 0 ∧ ∀ x : X,
        x ∈ L.obj.nonvanishingLocus (l z) ∨ x ∈ N.obj.nonvanishingLocus (r z) := by
  have w := cover_in_kernel L N a b (LinearMap.ker j).subtype l r (iso_on_kernel a j d i) v h g
  filter_upwards [w] with t u
  refine ⟨?_,u.2⟩
  intro x e k
  let y : LinearMap.ker j := ⟨x,k⟩
  have z : y = 0 := (injective_iff_map_eq_zero _).mp u.1 y e
  exact congrArg Subtype.val z

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
open Filter
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)


section
/-! A pair of sections on the actual twist lifts exactly when it satisfies the pole equation -/
abbrev pairSections (J : X.IdealSheafData) (V W : X.Modules) :=
  Γ(V ⊗ J.sheaf,⊤) × Γ(W ⊗ J.sheaf,⊤)

abbrev readPair (J : X.IdealSheafData) (x : Γ((D.along b).E ⊗ J.sheaf,⊤)) :
    pairSections J D.E V :=
  (((first D b) ▷ J.sheaf).app ⊤ x,((D.along b).p ▷ J.sheaf).app ⊤ x)

def pairAgrees (J : X.IdealSheafData) (y : pairSections J D.E V) : Prop :=
  (D.p ▷ J.sheaf).app ⊤ y.1 = (b ▷ J.sheaf).app ⊤ y.2

include P in
theorem pair_lifts (y : pairSections J D.E V) (h : pairAgrees D b J y) :
    ∃ x : Γ((D.along b).E ⊗ J.sheaf,⊤), readPair D b J x = y := by
  let _ := twist_equiv P
  have sq := ((IsPullback.of_hasPullback D.p b).map (tensorRight J.sheaf)).map
    ((sectionsFunctor (⊤ : X.Opens)) ⋙ forget (ModuleCat Γ(X,⊤)))
  obtain ⟨x,i,k⟩ := Limits.Types.exists_of_isPullback sq y.1 y.2 h
  exact ⟨x,Prod.ext i k⟩

include P in
theorem pair_injective : Function.Injective (readPair D b J) := by
  let _ := twist_equiv P
  have sq := ((IsPullback.of_hasPullback D.p b).map (tensorRight J.sheaf)).map
    ((sectionsFunctor (⊤ : X.Opens)) ⋙ forget (ModuleCat Γ(X,⊤)))
  intro x y e
  exact Limits.Types.ext_of_isPullback sq (x₁:=x) (y₁:=y)
    (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem pair_matches (x : Γ((D.along b).E ⊗ J.sheaf,⊤)) :
    pairAgrees D b J (readPair D b J x) := by
  have h : first D b ≫ D.p = (D.along b).p ≫ b := Limits.pullback.condition
  let F := tensorRight J.sheaf
  have g := (F.map_comp (first D b) D.p).symm.trans
    ((congrArg F.map h).trans (F.map_comp (D.along b).p b))
  exact congrArg (fun m : (D.along b).E ⊗ J.sheaf ⟶ T ⊗ J.sheaf => m.app ⊤ x) g
end

section
/-! Read the projected third jet on the second component of the matching pair -/
def markCondition (I J : X.IdealSheafData) {V : X.Modules}
    (m : Γ(V ⊗ J.sheaf,⊤)) : Prop :=
  I.subschemeι.pullbackSectionsLE V ⊤ ⊤ I.subschemeι.preimage_top.ge
    ((includeIdeal V J).app ⊤ m) = 0

theorem mark_on_quotient (f : W ⟶ V) (s : Γ(W ⊗ J.sheaf,⊤)) :
    s ∈ kernelAt K I J f ↔ markCondition I J (V:=V) ((f ▷ J.sheaf).app ⊤ s) := by
  have n := congrArg (fun m : W ⊗ J.sheaf ⟶ V => m.app ⊤ s)
    (actual_includeIdeal_line_naturality J f)
  unfold markCondition
  change _ ↔ I.subschemeι.pullbackSectionsLE V ⊤ ⊤ I.subschemeι.preimage_top.ge
    (((f ▷ J.sheaf) ≫ includeIdeal V J).app ⊤ s) = 0
  rw [← n]
  exact Iff.rfl

theorem mark_on_pair (s : Γ((D.along b).E ⊗ J.sheaf,⊤)) :
    s ∈ kernelAt K I J (D.along b).p ↔
      markCondition I J (V:=V) (readPair D b J s).2 :=
  mark_on_quotient I (D.along b).p s
end

section
/-! An actual invertible sheaf on the tensor product with the prescribed ideal -/
def lineOnTwist (M : InvertibleSheaf X) (P : J.IsEffectiveCartier) : InvertibleSheaf X :=
  ⟨M.obj ⊗ J.sheaf, (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso
    (M.tensorProductObjIso P.toInvertibleSheaf) inferInstance⟩

theorem zero_under_map (f : V ⟶ W) (v : Γ(V,⊤))
    (h : g.pullbackSectionsLE V ⊤ ⊤ g.preimage_top.ge v = 0) :
    g.pullbackSectionsLE W ⊤ ⊤ g.preimage_top.ge (f.app ⊤ v) = 0 := by
  rw [← g.pullbackSectionsLE_naturality V ⊤ ⊤ g.preimage_top.ge f v,h]
  exact map_zero _

theorem pair_zero_read (s : Γ((D.along b).E ⊗ J.sheaf,⊤))
    (h : g.pullbackSectionsLE ((D.along b).E ⊗ J.sheaf) ⊤ ⊤ g.preimage_top.ge s = 0) :
    g.pullbackSectionsLE (D.E ⊗ J.sheaf) ⊤ ⊤ g.preimage_top.ge (readPair D b J s).1 = 0 ∧
    g.pullbackSectionsLE (V ⊗ J.sheaf) ⊤ ⊤ g.preimage_top.ge (readPair D b J s).2 = 0 :=
  ⟨zero_under_map g (first D b ▷ J.sheaf) s h,
   zero_under_map g ((D.along b).p ▷ J.sheaf) s h⟩
end

section
/-! Matching, the projected jet and the two value tests on a common section space -/
def vanishesOn (J : X.IdealSheafData) (V : X.Modules) (x : Γ(V,⊤)) : Prop :=
  J.subschemeι.pullbackSectionsLE V ⊤ ⊤ J.subschemeι.preimage_top.ge x = 0

def separatedJets (I J : X.IdealSheafData) : Prop :=
  ∀ y : pairSections J D.E V, pairAgrees D b J y → markCondition I J (V:=V) y.2 →
    vanishesOn J (D.E ⊗ J.sheaf) y.1 → vanishesOn J (V ⊗ J.sheaf) y.2 → y = 0

def coveredPair (I J : X.IdealSheafData) : Prop :=
  ∃ y : pairSections J D.E V, pairAgrees D b J y ∧ markCondition I J (V:=V) y.2 ∧
    ∀ x : X, let u := X.fromSpecResidueField x
      u.pullbackSectionsLE (D.E ⊗ J.sheaf) ⊤ ⊤ u.preimage_top.ge y.1 ≠ 0 ∨
      u.pullbackSectionsLE (V ⊗ J.sheaf) ⊤ ⊤ u.preimage_top.ge y.2 ≠ 0

include P in
theorem contains_of_pair (h : coveredPair D b I J) :
    containsGood K I J (D.along b).p := by
  obtain ⟨y,h,m,s⟩ := h
  obtain ⟨t,rfl⟩ := pair_lifts P D b y h
  refine ⟨⟨t,(mark_on_pair I D b t).mpr m⟩,?_⟩
  intro x e
  rw [← (X.fromSpecResidueField x).pullbackSectionsLE_top] at e
  obtain ⟨a,b₁⟩ := pair_zero_read (X.fromSpecResidueField x) D b t e
  exact (s x).elim (fun n => n a) (fun n => n b₁)

include P in
theorem injective_of_separated (h : separatedJets D b I J) :
    Function.Injective (fun t : kernelAt K I J (D.along b).p =>
      J.subschemeι.pullbackSectionsLE ((D.along b).E ⊗ J.sheaf) ⊤ ⊤
        J.subschemeι.preimage_top.ge t.val) := by
  intro u v e
  apply sub_eq_zero.mp
  let x := u - v
  change x = 0
  have k : vanishesOn J _ x.val :=
    (map_sub (J.subschemeι.pullbackSectionsLE ((D.along b).E ⊗ J.sheaf) ⊤ ⊤
      J.subschemeι.preimage_top.ge) u.val v.val).trans (sub_eq_zero.mpr e)
  obtain ⟨a,c₀⟩ := pair_zero_read J.subschemeι D b x.val k
  have n := h _ (pair_matches D b x.val) ((mark_on_pair _ D b _).mp x.property) a c₀
  apply Subtype.ext
  apply pair_injective P D b
  exact n.trans (Prod.ext (map_zero _).symm (map_zero _).symm)
end

section
/-! The two linear maps on a fixed space of twisted pairs -/
variable (K J)
variable [I.subscheme.Over (Spec (.of K))] [I.subschemeι.IsOver (Spec (.of K))]
  [J.subscheme.Over (Spec (.of K))] [J.subschemeι.IsOver (Spec (.of K))]


abbrev jetTarget (I : X.IdealSheafData) (V : X.Modules) :=
  Γ((Scheme.Modules.pullback I.subschemeι).obj V,⊤)

def matchEquations :
    pairSections J D.E V →ₗ[K] Γ(T ⊗ J.sheaf,⊤) × jetTarget I V :=
  let l := LinearMap.fst K Γ(D.E ⊗ J.sheaf,⊤) Γ(V ⊗ J.sheaf,⊤)
  let r := LinearMap.snd K Γ(D.E ⊗ J.sheaf,⊤) Γ(V ⊗ J.sheaf,⊤)
  ((linear K (D.p ▷ J.sheaf)).comp l - (linear K (b ▷ J.sheaf)).comp r).prod
    ((restrictSections (K:=K) I.subschemeι V).comp ((linear K (includeIdeal V J)).comp r))

def readBoth (V W : X.Modules) :
    pairSections J V W →ₗ[K] jetTarget J (V ⊗ J.sheaf) × jetTarget J (W ⊗ J.sheaf) :=
  LinearMap.prodMap (restrictSections (K:=K) J.subschemeι (V ⊗ J.sheaf))
    (restrictSections (K:=K) J.subschemeι (W ⊗ J.sheaf))

omit [J.subscheme.Over (Spec (.of K))] [J.subschemeι.IsOver (Spec (.of K))] in
theorem match_zero (y : pairSections J D.E V) :
    matchEquations K J I D b y = 0 ↔ pairAgrees D b J y ∧ markCondition I J (V:=V) y.2 := by
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst h),congrArg Prod.snd h⟩
  · rintro ⟨a,g⟩
    exact Prod.ext (sub_eq_zero.mpr a) g

theorem read_both_zero (y : pairSections J V W) :
    readBoth K J V W y = 0 ↔
      vanishesOn J (V ⊗ J.sheaf) y.1 ∧ vanishesOn J (W ⊗ J.sheaf) y.2 :=
  ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩
end

section
/-! A linear variation on the original row is still linear after twisting by the moving point -/
include P in
theorem twist_slide (t : K) :
    slide c b t ▷ J.sheaf = slide (c ▷ J.sheaf) (b ▷ J.sheaf) t := by
  let _ := twist_equiv P
  let F := tensorRight J.sheaf
  change F.map (slide c b t) = slide (F.map c) (F.map b) t
  have r : F.map (T.globalSectionsSmul (baseRingToGlobalSections K X t)) =
      (F.obj T).globalSectionsSmul (baseRingToGlobalSections K X t) :=
    scalar_right P.toInvertibleSheaf T _
  rw [slide,slide,Functor.map_add,Functor.map_comp,r]

include P in
theorem linear_twist_slide (t : K) (m : Γ(V ⊗ J.sheaf,⊤)) :
    (slide c b t ▷ J.sheaf).app ⊤ m =
      (b ▷ J.sheaf).app ⊤ m + t • (c ▷ J.sheaf).app ⊤ m := by
  rw [twist_slide P b c,slide,Hom.add_app,Hom.comp_app]
  change (b ▷ J.sheaf).app ⊤ m + ((T ⊗ J.sheaf).globalSectionsSmul (baseRingToGlobalSections K X t)).app ⊤
    ((c ▷ J.sheaf).app ⊤ m) = _
  rw [globalSectionsSmul_app_top_apply,base_smul_globalSections K X _ t]
end

section
/-! The moving equation differs only in the sheaf matching component -/
variable (K J)
variable [I.subscheme.Over (Spec (.of K))] [I.subschemeι.IsOver (Spec (.of K))]


def equationChange :
    pairSections J D.E V →ₗ[K] Γ(T ⊗ J.sheaf,⊤) × jetTarget I V :=
  (-(linear K (c ▷ J.sheaf)).comp (LinearMap.snd K Γ(D.E ⊗ J.sheaf,⊤)
    Γ(V ⊗ J.sheaf,⊤))).prod 0

include P in
theorem vary_matching (t : K) :
    matchEquations K J I D (slide c b t) =
      matchEquations K J I D b + t • equationChange K J I D c := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change (D.p ▷ J.sheaf).app ⊤ x.1 - (slide c b t ▷ J.sheaf).app ⊤ x.2 =
      ((D.p ▷ J.sheaf).app ⊤ x.1 - (b ▷ J.sheaf).app ⊤ x.2) +
        t • (-((c ▷ J.sheaf).app ⊤ x.2))
    rw [linear_twist_slide P b c,smul_neg,sub_add_eq_sub_sub,sub_eq_add_neg _ (t • _)]
  · change (matchEquations K J I D b x).2 = (matchEquations K J I D b x).2 +
      t • (0 : jetTarget I V)
    rw [smul_zero,add_zero]
end

section
/-! Translate both geometric properties into the linear observation and a proper generation test -/
variable (K J)
variable [I.subscheme.Over (Spec (.of K))] [I.subschemeι.IsOver (Spec (.of K))]
  [J.subscheme.Over (Spec (.of K))] [J.subschemeι.IsOver (Spec (.of K))]


theorem separated_iff :
    separatedJets D b I J ↔
    ∀ y : pairSections J D.E V, matchEquations K J I D b y = 0 →
      readBoth K J D.E V y = 0 → y = 0 := by
  constructor
  · intro h y m e
    obtain ⟨a,r⟩ := (match_zero K J I D b y).mp m
    obtain ⟨z,u⟩ := (read_both_zero K J y).mp e
    exact h y a r z u
  intro h y a r z u
  exact h y ((match_zero K J I D b y).mpr ⟨a,r⟩) ((read_both_zero K J y).mpr ⟨z,u⟩)

omit [J.subscheme.Over (Spec (.of K))] [J.subschemeι.IsOver (Spec (.of K))] in
theorem covered_iff
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (D.E ⊗ J.sheaf)]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (V ⊗ J.sheaf)] :
    coveredPair D b I J ↔ ∃ y : pairSections J D.E V,
      matchEquations K J I D b y = 0 ∧ ∀ x : X,
        x ∈ (D.E ⊗ J.sheaf).nonvanishingLocus y.1 ∨
        x ∈ (V ⊗ J.sheaf).nonvanishingLocus y.2 := by
  unfold coveredPair
  apply exists_congr
  intro y
  rw [match_zero,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  exact or_congr
    (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero y.1 (Opens.mem_top x)).symm
    (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero y.2 (Opens.mem_top x)).symm
end

section
/-! A good pair persists along an arbitrary direction in the original sheaf Hom space -/
variable (K J)
variable [I.subscheme.Over (Spec (.of K))] [I.subschemeι.IsOver (Spec (.of K))]
  [J.subscheme.Over (Spec (.of K))] [J.subschemeι.IsOver (Spec (.of K))]


structure MatchingIndex (V : X.Modules) : Prop where
  domain : Module.Finite K (pairSections J D.E V)
  target : Module.Finite K (Γ(T ⊗ J.sheaf,⊤) × jetTarget I V)
  observation : Module.Finite K (jetTarget J (D.E ⊗ J.sheaf) × jetTarget J (V ⊗ J.sheaf))
  size : finrank K (Γ(T ⊗ J.sheaf,⊤) × jetTarget I V) +
    finrank K (jetTarget J (D.E ⊗ J.sheaf) × jetTarget J (V ⊗ J.sheaf)) ≤
      finrank K (pairSections J D.E V)

include P in
theorem deform_pairs [IsProper (X ↘ Spec (.of K))]
    [i : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (D.E ⊗ J.sheaf)]
    [j : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (V ⊗ J.sheaf)]
    (d : MatchingIndex K J I D V) (s : separatedJets D b I J) (h : coveredPair D b I J) :
    ∀ᶠ t : K in cofinite, separatedJets D (slide c b t) I J ∧
      coveredPair D (slide c b t) I J := by
  let _ := d.domain
  let _ := d.target
  let _ := d.observation
  obtain ⟨v,z,g⟩ := (covered_iff K J I D b).mp h
  have q := cover_with_observation (X:=X) ⟨_,i⟩ ⟨_,j⟩ (matchEquations K J I D b)
    (equationChange K J I D c) (readBoth K J D.E V)
    (LinearMap.fst K _ _) (LinearMap.snd K _ _) d.size
    ((separated_iff K J I D b).mp s) v z g
  filter_upwards [q] with t w
  rw [separated_iff K J I D,covered_iff K J I D,vary_matching K J P I D b c]
  exact w
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
