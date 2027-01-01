import EPIPaperICommonFibreFastBound
import EPIPaperICommonSymmetricCanonicalPoleChart

/-! I, §7.5. Extend the prescribed binary frame and twisting generator over the same affine neighbourhood without losing any of the closed open. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! Semilinear coordinates and change-of-frame determinants over arbitrary commutative rings. -/
open Module
variable {R S M N ι : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Fintype ι]
  {φ : R →+* S} (F : M →ₛₗ[φ] N) (b : Basis ι R M) (c : Basis ι S N)
  (bc : ∀ j, F (b j) = c j)
include bc

theorem semilinear_coordinates (v : M) :
    c.equivFun (F v) = fun j => φ (b.repr v j) := by
  rw [← LinearEquiv.eq_symm_apply,c.equivFun_symm_apply]
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum,map_smulₛₗ,bc]

theorem semilinear_onto (q : Function.Surjective φ) : Function.Surjective F := by
  intro w
  choose f hf using fun j => q (c.repr w j)
  refine ⟨∑ j, f j • b j,?_⟩
  simp only [map_sum,map_smulₛₗ,bc,hf,c.sum_repr]

theorem semilinear_volume [DecidableEq ι] (v : ι → M) :
    φ (b.det v) = c.det (F ∘ v) := by
  rw [Basis.det_apply,Basis.det_apply,RingHom.map_det]
  congr 1
  ext i j
  exact (congrFun (semilinear_coordinates F b c bc (v j)) i).symm

theorem semilinear_unit [DecidableEq ι] (v : ι → M) (hv : IsUnit (φ (b.det v))) :
    ∃ d : Basis ι S N, ∀ j, F (v j) = d j := by
  rw [semilinear_volume F b c bc] at hv
  obtain ⟨h,z⟩ := c.is_basis_iff_det.mpr hv
  exact ⟨Basis.mk h z.ge,by intro j; rw [Basis.coe_mk]; rfl⟩
end

section
/-! Restriction of a basis and the locus where a pair becomes a basis. -/
variable [V.IsQuasicoherent] {O : X.Opens}

theorem restrict_pair (f : O ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen O) (b : Pair V U) :
    ∃ c : Pair V O, ∀ j, shrink V f (b j) = c j := by
  let : Algebra Γ(X,U) Γ(X,O) := (baseMap f).toAlgebra
  let : Module Γ(X,U) Γ(V,O) := Module.compHom _ (algebraMap Γ(X,U) Γ(X,O))
  have : IsScalarTower Γ(X,U) Γ(X,O) Γ(V,O) := .of_algebraMap_smul fun _ _ => rfl
  have d := V.isBaseChange_sectionsRestrictionLinearMap h k f.le (fun _ => rfl)
  let b₀ : Module.Basis Bool Γ(X,U) Γ(V,U) := b
  let c₀ : Module.Basis Bool Γ(X,O) Γ(V,O) := d.basis b₀
  exact ⟨c₀,fun i => (d.basis_apply b₀ i).symm⟩

theorem basic_pair (h : IsAffineOpen U) (b : Pair V U)
    (v : Bool → (sectionsFunctor U).obj V) :
    ∃ c : Pair V (X.basicOpen (b.det v)),
      ∀ j, shrink V (homOfLE (X.basicOpen_le (b.det v))) (v j) = c j := by
  let f := homOfLE (X.basicOpen_le (b.det v))
  obtain ⟨r,w⟩ := restrict_pair f h (h.basicOpen _) b
  exact semilinear_unit (shrink V f) b r w v (X.toRingedSpace.isUnit_res_basicOpen _)

omit [V.IsQuasicoherent] in
theorem sectionMap_shrink (f : O ⟶ U) (x : (sectionsFunctor U).obj V) :
    sectionMap g V O (shrink V f x) =
    shrink ((pullback g).obj V) ((TopologicalSpace.Opens.map g.base).map f)
      (sectionMap g V U x) :=
  (g.pullbackSections_restrict V U f x).symm
end

section
/-! An arbitrary chosen closed frame extends over one affine neighbourhood, without shrinking its closed part. -/
variable [V.IsQuasicoherent] [IsClosedImmersion g]

set_option maxRecDepth 4000 in
theorem lift_pair (h : IsAffineOpen U) (b : Pair V U) (d : Pair ((pullback g).obj V) (g ⁻¹ᵁ U)) :
    ∃ (O : X.Opens) (_ : IsAffineOpen O) (f : O ⟶ U), g ⁻¹ᵁ O = g ⁻¹ᵁ U ∧
      ∃ a : Pair V O, ∀ j, sectionMap g V O (a j) =
        shrink ((pullback g).obj V) ((TopologicalSpace.Opens.map g.base).map f) (d j) := by
  obtain ⟨c,bc⟩ := pair_fibre g h (h.preimage g) b
  have onto := semilinear_onto (sectionMap g V U) b c bc (g.app_surjective U h)
  choose v hv using fun j => onto (d j)
  have e : sectionMap g V U ∘ v = ⇑d := funext hv
  have w : IsUnit ((g.app U).hom (b.det v)) := by
    rw [semilinear_volume (sectionMap g V U) b c bc,e]
    exact c.isUnit_det d
  obtain ⟨a,ha⟩ := basic_pair h b v
  refine ⟨_,h.basicOpen (b.det v),homOfLE (X.basicOpen_le _),?_,a,?_⟩
  · rw [Scheme.preimage_basicOpen]
    exact Y.basicOpen_of_isUnit w
  intro j
  rw [← ha,sectionMap_shrink,hv]
end

section
/-! Lift a specified twisting generator over the same closed open. -/
variable {O : X.Opens}

theorem LineFrame.onPreimage_shrink (f : O ⟶ U) (e : LineFrame T U) :
    ((e.restrict f).onPreimage g).section₀ =
      ((e.onPreimage g).restrict ((TopologicalSpace.Opens.map g.base).map f)).section₀ :=
  sectionMap_shrink g f e.section₀

theorem lift_twist [IsClosedImmersion g] (h : IsAffineOpen U)
    (l : LineFrame T U) (d : LineFrame ((pullback g).obj T) (g ⁻¹ᵁ U)) :
    ∃ (O : X.Opens) (_ : IsAffineOpen O) (f : O ⟶ U), g ⁻¹ᵁ O = g ⁻¹ᵁ U ∧
      ∃ e : LineFrame T O, (e.onPreimage g).section₀ =
        (d.restrict ((TopologicalSpace.Opens.map g.base).map f)).section₀ := by
  obtain ⟨u,hu⟩ := d.ratio (l.onPreimage g)
  obtain ⟨a,ha⟩ := g.app_surjective U h (u : Γ(Y,g ⁻¹ᵁ U))
  let f := homOfLE (X.basicOpen_le a)
  have h₁ : IsUnit (baseMap f a) := X.toRingedSpace.isUnit_res_basicOpen a
  refine ⟨_,h.basicOpen a,f,?_,(l.restrict f).rescaled h₁,?_⟩
  · rw [Scheme.preimage_basicOpen,ha]
    exact Y.basicOpen_of_isUnit u.isUnit
  let t := (TopologicalSpace.Opens.map g.base).map f
  have h₂ : sectionMap g T U (a • l.section₀) = d.section₀ := by
    refine ((sectionMap g T U).map_smulₛₗ a l.section₀).trans ?_
    change g.app U a • (l.onPreimage g).section₀ = _
    rw [ha,hu]
  have h₃ := sectionMap_shrink g f (a • l.section₀)
  rw [h₂] at h₃
  change sectionMap g T _ (baseMap f a • shrink T f l.section₀) =
    shrink ((pullback g).obj T) t d.section₀
  exact (congrArg (sectionMap g T _) ((shrink T f).map_smulₛₗ a l.section₀).symm).trans h₃
end

section
/-! Closed-frame tests are unchanged by restriction along an equality of opens. -/
variable {O : X.Opens} (P : ∀ W : X.Opens, Pair V W → LineFrame T W → Prop)

theorem same_frames (f : O ⟶ U) (r : O = U)
    {a : Pair V O} {d : Pair V U} {l : LineFrame T O} {e : LineFrame T U}
    (h : ∀ j, a j = shrink V f (d j))
    (k : l.section₀ = (e.restrict f).section₀) (q : P U d e) : P O a l := by
  subst O
  have z : f = 𝟙 U := Subsingleton.elim _ _
  subst f
  have hd : a = d := by
    refine DFunLike.ext _ _ ?_
    intro j
    exact (h j).trans (congrArg (fun m => (ConcreteCategory.hom m) (d j))
      (V.presheaf.map_id (op U)))
  have he : l = e := by
    have h₀ : l.section₀ = e.section₀ :=
      k.trans (congrArg (fun m => (ConcreteCategory.hom m) e.section₀)
        (T.presheaf.map_id (op U)))
    cases l
    cases e
    cases h₀
    rfl
  rw [hd,he]
  exact q
end

section
/-! Lift both frames over a single affine neighbourhood preserving any test of their restrictions. -/
variable [V.IsQuasicoherent] [IsClosedImmersion g]
  (P : ∀ W : Y.Opens, Pair ((pullback g).obj V) W → LineFrame ((pullback g).obj T) W → Prop)

set_option maxRecDepth 4000 in
theorem lift_frame_test (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    {d : Pair ((pullback g).obj V) (g ⁻¹ᵁ U)} {e : LineFrame ((pullback g).obj T) (g ⁻¹ᵁ U)}
    (q : P _ d e) :
    ∃ (O : X.Opens) (_ : IsAffineOpen O), O ≤ U ∧ g ⁻¹ᵁ O = g ⁻¹ᵁ U ∧
      ∃ (a : Pair V O) (L : LineFrame T O) (c : Pair ((pullback g).obj V) (g ⁻¹ᵁ O)),
        (∀ j, sectionMap g V O (a j) = c j) ∧ P _ c (L.onPreimage g) := by
  obtain ⟨Z,k,f,r,F,hF⟩ := lift_twist g h l e
  obtain ⟨d',hd'⟩ := restrict_pair ((TopologicalSpace.Opens.map g.base).map f)
    (h.preimage g) (k.preimage g) d
  have q' : P _ d' (F.onPreimage g) :=
    same_frames P _ r (fun j => (hd' j).symm) hF q
  obtain ⟨b',_⟩ := restrict_pair f h k b
  obtain ⟨O,u,v,s,a,ha⟩ := lift_pair g k b' d'
  obtain ⟨c,hc⟩ := pair_fibre g u (u.preimage g) a
  exact ⟨O,u,v.le.trans f.le,s.trans r,a,F.restrict v,c,hc,
    same_frames P _ s (fun j => (hc j).symm.trans (ha j))
      (LineFrame.onPreimage_shrink g v F) q'⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
