import EPIPaperICommonSymmetricTwistedSections
import EPINativeMatchedPoleFirstOrderFixedRow

/-! An injective evaluation on the marked kernel, one good member and the same original extension -/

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

section
/-! Detect a restricted arrow from O by the pullback of its global section -/
abbrev arrowOf (T : X.Modules) (s : Γ(T,⊤)) : 𝟙_ X.Modules ⟶ T :=
  T.unitHomEquivTop.symm s

theorem value_arrow (T : X.Modules) (s : Γ(T,⊤)) :
    (arrowOf T s).app ⊤ (1 : Γ(X,⊤)) = s := T.unitHomEquivTop.apply_symm_apply _

theorem pull_unit_iff (a : 𝟙_ X.Modules ⟶ V) :
    (Scheme.Modules.pullback g).map a = 0 ↔
    g.pullbackSectionsLE V ⊤ ⊤ g.preimage_top.ge (a.app ⊤ (1 : Γ(X,⊤))) = 0 := by
  have e := g.pullbackSectionsLE_naturality (𝟙_ X.Modules) ⊤ ⊤ g.preimage_top.ge a
    (1 : Γ(X,⊤))
  rw [← e]
  exact ⟨fun h => by rw [h]; rfl,
    fun h => frame_kills ((unitFrame ⊤).over g g.preimage_top.ge) le_rfl h⟩

theorem projected_section_iff (s : Γ(T,⊤)) (i : T ⟶ V) (q : V ⟶ W) :
    (Scheme.Modules.pullback g).map ((arrowOf T s ≫ i) ≫ q) = 0 ↔
      ((Scheme.Modules.pullback g).map q).app ⊤
        (g.pullbackSectionsLE V ⊤ ⊤ g.preimage_top.ge (i.app ⊤ s)) = 0 := by
  rw [pull_unit_iff,Scheme.Hom.pullbackSectionsLE_naturality]
  change (g.pullbackSectionsLE W _ _ _ (q.app ⊤ (i.app ⊤ ((arrowOf T s).app ⊤ (1 : Γ(X,⊤))))) = 0) ↔ _
  rw [value_arrow]
end

section
/-! The affine pencil on the point is read directly on actual section pullbacks -/
theorem slide_section (s t : Γ(T,⊤)) (k : K) :
    (slide (arrowOf T s) (arrowOf T t) k).app ⊤ (1 : Γ(X,⊤)) = t + k • s := by
  rw [slide,Hom.add_app,Hom.comp_app]
  change (arrowOf T t).app ⊤ (1 : Γ(X,⊤)) +
    (T.globalSectionsSmul _).app ⊤ ((arrowOf T s).app ⊤ (1 : Γ(X,⊤))) = _
  rw [value_arrow,value_arrow,globalSectionsSmul_app_top_apply]
  rfl

theorem pull_slide [Y.Over (Spec (.of K))] [g.IsOver (Spec (.of K))]
    (s t : Γ(T,⊤)) (k : K) :
    g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge (t + k • s) =
      g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge t +
      k • g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge s := by
  have e (r : Γ(X,⊤)) : g.appLE ⊤ ⊤ g.preimage_top.ge r = g.appTop r := by
    exact ConcreteCategory.congr_hom g.appLE_eq_app r
  rw [map_add]
  refine congrArg (_ + ·) ?_
  change g.pullbackSectionsLE T _ _ _ (baseRingToGlobalSections K X k • s) = _
  refine ((g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge).map_smulₛₗ _ s).trans ?_
  exact congrArg (fun r : Γ(Y,⊤) => r • g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge s)
    ((e _).trans (g.appTop_baseRingToGlobalSections k))
end

section
/-! Any second value outside one line suffices when the fibre evaluation is injective -/
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module

theorem second_value (z : B) (e : z ≠ 0) (r : 1 < finrank K B) :
    ∃ y : B, ∀ t : K, y + t • z ≠ 0 := by
  by_contra! h
  have k : Submodule.span K {z} = (⊤ : Submodule K B) := by
    apply top_unique
    intro y _
    obtain ⟨t,v⟩ := h y
    exact Submodule.mem_span_singleton.mpr ⟨-t,by rw [neg_smul,← eq_neg_of_add_eq_zero_left v]⟩
  have f := finrank_span_singleton (K:=K) e
  rw [k,finrank_top] at f
  exact (ne_of_gt r) f

variable [J.subscheme.Over (Spec (.of K))] [J.subschemeι.IsOver (Spec (.of K))]
theorem free_of_values (d : B →ₗ[K] Γ((Scheme.Modules.pullback J.subschemeι).obj T,⊤))
    (hd : Function.Injective d) {z y : B} (nz : z ≠ 0) (m : ∀ t : K, y + t • z ≠ 0)
    {s t : Γ(T,⊤)}
    (v : d z = J.subschemeι.pullbackSectionsLE T ⊤ ⊤ J.subschemeι.preimage_top.ge s)
    (w : d y = J.subschemeι.pullbackSectionsLE T ⊤ ⊤ J.subschemeι.preimage_top.ge t) :
    freeAtPoint J K (arrowOf T s) (arrowOf T t) := by
  constructor
  · intro r
    apply nz
    apply hd
    rw [map_zero,v]
    rwa [pull_unit_iff,value_arrow] at r
  intro k r
  apply m k
  apply hd
  rw [map_zero,map_add,_root_.map_smul,v,w]
  rwa [pull_unit_iff,slide_section,pull_slide] at r
end

section
/-! An injective evaluation of the marked kernel and one good member give both arrows -/
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module

variable [J.subscheme.Over (Spec (.of K))] [J.subschemeι.IsOver (Spec (.of K))]

abbrev projectedZero (I : X.IdealSheafData) (q : V ⟶ W) (s : Γ(V,⊤)) : Prop :=
  ((Scheme.Modules.pullback I.subschemeι).map q).app ⊤
    (I.subschemeι.pullbackSectionsLE V ⊤ ⊤ I.subschemeι.preimage_top.ge s) = 0

theorem two_of_member {x : X} (h : x ∈ J.support) (I : X.IdealSheafData)
    (q : V ⟶ W) (r : J.comap I.subschemeι = ⊤) (e : 1 < finrank K B)
    (d : B →ₗ[K] Γ((Scheme.Modules.pullback J.subschemeι).obj (V ⊗ J.sheaf),⊤))
    (a : Function.Injective d)
    (k : ∀ y : B, ∃ t : Γ(V ⊗ J.sheaf,⊤),
      projectedZero I q ((includeIdeal V J).app ⊤ t) ∧
      d y = J.subschemeι.pullbackSectionsLE (V ⊗ J.sheaf) ⊤ ⊤ J.subschemeι.preimage_top.ge t)
    (z : B) (s : Γ(V ⊗ J.sheaf,⊤))
    (p : projectedZero I q ((includeIdeal V J).app ⊤ s))
    (v : d z = J.subschemeι.pullbackSectionsLE (V ⊗ J.sheaf) ⊤ ⊤ J.subschemeι.preimage_top.ge s)
    (L : InvertibleSheaf X) (u : extendsTo (arrowOf _ s) L.obj) :
    twoArrows K P I q := by
  have n : z ≠ 0 := by
    intro l
    obtain ⟨π,w,m⟩ := u
    apply fibre_of_subline (D:=unitBundle _) (M:=L) m J h
    rw [pull_unit_iff,value_arrow,← v,l,map_zero]
  obtain ⟨y,t⟩ := second_value z n e
  obtain ⟨b,o,j⟩ := k y
  exact two_of_twisted P I q r (arrowOf _ s) (arrowOf _ b) L u
    (free_of_values d a n t v j) ((projected_section_iff _ _ _ _).mpr p)
    ((projected_section_iff _ _ _ _).mpr o)
end

section
/-! Read the given first-order lifting on B_Q without reselecting the extension or the pole -/
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)

def saturatedSections (V : X.Modules) : Prop :=
  ∀ s : Γ(V,⊤), (∀ x : X, (X.fromSpecResidueField x).pullbackSections V ⊤ s ≠ 0) →
    ∃ L : InvertibleSheaf X, extendsTo (arrowOf V s) L.obj

theorem matched_to_arrows (e : J = o.ker ^ 1) {x : X} (h : x ∈ J.support)
    (r : J.comap I.subschemeι = ⊤) :
    let _ : Module K Γ(R.E,⊤) := globalSectionsBaseModule K X R.E
    ∀ (A : Submodule K Γ(R.E,⊤)) [Module.Finite K A] (_ : finrank K A = 4)
    (_ : Function.Bijective (fun t : A => (o.ker^2).subschemeι.pullbackSectionsLE R.E ⊤ ⊤
      (o.ker^2).subschemeι.preimage_top.ge t.val))
    (_ : ∀ t : Γ(R.E,⊤), t ∈ A ↔ projectedZero I R.p t)
    {L : X.Modules} {f : R.E ⟶ L} {l : Γ(L,⊤)} {y : Γ(M.obj ⊗ I.sheaf,⊤)}
    (_ : MatchedPoleFirstOrderData K M R I o L f l y)
    (_ : saturatedSections (R.E ⊗ J.sheaf)), twoArrows K P I R.p := by
  intro _ A _ n u b L f l y a m
  subst J
  let J := o.ker^1
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  obtain ⟨B,hB,p,_,d,c,t,z,_,_,_,s,k,v,w⟩ := a.data A n u b
  obtain ⟨N,S⟩ := m s w
  refine two_of_member P h I R.p r (B:=B) (by omega) d c.1 ?_ z s ?_ v N S
  · intro u
    obtain ⟨a,⟨g,j⟩,_⟩ := t u
    exact ⟨a,(b _).mp (g.symm ▸ u.val.property),j⟩
  · exact (b _).mp (k.symm ▸ z.val.property)
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
