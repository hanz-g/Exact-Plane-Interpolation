import EPIPaperICommonSymmetricTranslateSubline
import EPIPaperICommonTopIdeal
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-! Two global arrows with one nonzero quotient value give the directions of the moving line -/

/-! Only a single fibre determinant is needed to test the moving line -/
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
variable (τ : AtTrace (K:=K) J K) (h : τ.g (closedPoint (PowerSeries K)) ∈ U)
attribute [local instance] openAlgebra
open Filter
variable (P : J.IsEffectiveCartier) (b : Pair V U) (p : LineFrame (withPole P).obj U)
variable (i a : (withPole P).obj ⟶ V)

def independentAtPole : Prop :=
  poleCoords τ h P b p a false * poleCoords τ h P b p i true -
    poleCoords τ h P b p a true * poleCoords τ h P b p i false ≠ 0

theorem normalized_coords (t k : K) (l : Bool) :
    poleCoords τ h P b p (normalizedSlide i a t k) l =
      k * (poleCoords τ h P b p a l + t * poleCoords τ h P b p i l) := by
  unfold poleCoords
  rw [normalized_value]
  erw [_root_.map_smul b.repr,map_add b.repr,_root_.map_smul b.repr,Finsupp.smul_apply,Finsupp.add_apply,
    Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]
  simp only [map_add,map_mul,τ.constant]
  change PowerSeries.constantCoeff (PowerSeries.C k) * (_ + PowerSeries.constantCoeff (PowerSeries.C t) * _) = _
  rw [PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_C]

theorem pole_multiple (g : (withPole P).obj ⟶ (withPole P).obj) (l : Bool) :
    poleCoords τ h P b p (g ≫ i) l =
      PowerSeries.constantCoeff (τ.read h (p.synthesis.symm (g.app U p.section₀))) *
        poleCoords τ h P b p i l := by
  let r := p.synthesis.symm (g.app U p.section₀)
  have k : r • p.section₀ = g.app U p.section₀ := p.synthesis.apply_symm_apply _
  unfold poleCoords
  have t : (g ≫ i).app U p.section₀ = r • i.app U p.section₀ :=
    (congrArg (i.app U) k.symm).trans (i.app_smul _ _)
  rw [t]
  erw [_root_.map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,map_mul]

variable {L : InvertibleSheaf X} {π : V ⟶ L.obj} {u : i ≫ π = 0}
  (d : (ShortComplex.mk _ _ u).ShortExact) (n : independentAtPole τ h P b p i a)

include d n in
theorem projection_of_independent : a ≫ π ≠ 0 := by
  intro m
  obtain ⟨g,e⟩ := KernelFork.IsLimit.lift' d.fIsKernel a m
  apply n
  change g ≫ i = a at e
  subst a
  rw [pole_multiple,pole_multiple]
  ring

include d n in
theorem fibre_from_two [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    (I : X.IdealSheafData) (q : V ⟶ W)
    (s : (Scheme.Modules.pullback I.subschemeι).map (i ≫ q) = 0)
    (r : (Scheme.Modules.pullback I.subschemeι).map (a ≫ q) = 0) :
    firstFibre τ h P I b p q := by
  have x := projection_of_independent (L:=L) τ h P b p i a d n
  have y := cofinite_subline (D:=withPole P) (M:=L) (K:=K) d a x
  filter_upwards [slope_choice n y] with t ht
  obtain ⟨v,k,z,l,m₀,m₁⟩ := ht
  obtain ⟨π',w,u⟩ := normalized_exact i a v k l z
  exact ⟨normalizedSlide i a v k,L,π',w,u,normalized_direction _ _ _ _ _ _ s r,
    (normalized_coords τ h P b p i a v k false).trans m₀,
    (normalized_coords τ h P b p i a v k true).trans m₁⟩

include h in
theorem pole_arrow_zero [QuasiSeparatedSpace X] [IsSeparated (X ↘ Spec (.of K))]
    (x : RationalSection K J) (g : IsAffineOpen U)
    (c : ∀ l, poleCoords τ h P b p a l = 0) :
    (Scheme.Modules.pullback J.subschemeι).map a = 0 := by
  have u : ⊤ ≤ J.subschemeι ⁻¹ᵁ U :=
    fun y _ => τ.support x h (J.range_subschemeι.subset ⟨y,rfl⟩)
  apply frame_kills (p.onPreimage J.subschemeι) u
  refine (J.subschemeι.pullbackSections_naturality (withPole P).obj U a p.section₀).trans ?_
  have k (l) : J.subschemeι.app U (b.repr (a.app U p.section₀) l) = 0 :=
    J.mem_sections_iff.mp ((vanishing_test τ h x g _).mpr (c l))
  have t := pair_split b (a.app U p.section₀)
  erw [t,map_add,map_smulₛₗ,map_smulₛₗ,k,k,zero_smul,zero_smul,zero_add]

theorem slide_coords (t : K) (l : Bool) :
    poleCoords τ h P b p (slide i a t) l =
      poleCoords τ h P b p a l + t * poleCoords τ h P b p i l := by
  have y : normalizedSlide i a t (1 : K) = slide i a t := by
    rw [normalizedSlide,map_one,globalSectionsSmul_one,Category.id_comp]
  rw [← y,normalized_coords,one_mul]

def freeAtPoint {D V : X.Modules} (J : X.IdealSheafData) (K : Type u) [Field K]
    [X.Over (Spec (.of K))] (i a : D ⟶ V) : Prop :=
  (Scheme.Modules.pullback J.subschemeι).map i ≠ 0 ∧
  ∀ t : K, (Scheme.Modules.pullback J.subschemeι).map (slide i a t) ≠ 0

theorem det_or_multiple {a b c d : K}
    (w : a*d-b*c = 0) (m : ¬ (c = 0 ∧ d = 0)) :
    ∃ t : K, a + t*c = 0 ∧ b + t*d = 0 := by
  by_cases l : c = 0
  · have e : d ≠ 0 := fun r => m ⟨l,r⟩
    refine ⟨-b/d,?_,by rw [div_mul_cancel₀ _ e,add_neg_cancel]⟩
    apply mul_right_cancel₀ e
    rw [l,mul_zero,add_zero,zero_mul]
    simpa [l] using w
  refine ⟨-a/c,by rw [div_mul_cancel₀ _ l,add_neg_cancel],?_⟩
  apply mul_right_cancel₀ l
  rw [add_mul,mul_right_comm _ d,div_mul_cancel₀ _ l,zero_mul]
  linear_combination -w

theorem det_of_free [QuasiSeparatedSpace X] [IsSeparated (X ↘ Spec (.of K))]
    (x : RationalSection K J) (g : IsAffineOpen U) (r : freeAtPoint J K i a) :
    independentAtPole τ h P b p i a := by
  intro e
  obtain ⟨t,v,w⟩ := det_or_multiple e (by
    rintro ⟨l,k⟩
    exact r.1 (pole_arrow_zero τ h P b p i x g (fun | false => l | true => k)))
  apply r.2 t
  apply pole_arrow_zero τ h P b p _ x g
  intro j
  rw [slide_coords]
  cases j
  · exact v
  · exact w

def twoArrows (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (P : J.IsEffectiveCartier) (I : X.IdealSheafData) (q : V ⟶ W) : Prop :=
  ∃ (i a : (withPole P).obj ⟶ V) (L : InvertibleSheaf X),
    extendsTo i L.obj ∧ freeAtPoint J K i a ∧
    (Scheme.Modules.pullback I.subschemeι).map (i ≫ q) = 0 ∧
    (Scheme.Modules.pullback I.subschemeι).map (a ≫ q) = 0

theorem directions_of_two [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] (x : RationalSection K J)
    (I : X.IdealSheafData) {M : InvertibleSheaf X} (j : 𝟙_ X.Modules ⟶ V) (q : V ⟶ M.obj)
    (l : twoArrows K P I q) :
    hitsDirections (M:=M) τ P I j q := by
  let _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of K))
  obtain ⟨i,a,L,⟨π,z,d⟩,r,s,t⟩ := l
  intro U h g b p _ _ _ _ _ _
  exact fibre_from_two (L:=L) τ h P b p i a d (det_of_free τ h P b p i a x g r) I q s t

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame

/-! A morphism vanishing over a closed subscheme factors through the twisted bundle -/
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
open Hartogs
variable {D M : InvertibleSheaf X}

theorem through_ideal (B : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X) (I : X.IdealSheafData)
    (i : T ⟶ B.obj) (w : (Scheme.Modules.pullback I.subschemeι).map i = 0) :
    ∃ r : T ⟶ B.obj ⊗ I.sheaf, r ≫ includeIdeal B.obj I = i := by
  have e : i ≫ (pullbackPushforwardAdjunction I.subschemeι).unit.app B.obj = 0 := by
    refine ((pullbackPushforwardAdjunction I.subschemeι).unit.naturality i).trans ?_
    rw [Functor.comp_map,w,Functor.map_zero,Limits.comp_zero]
  rw [← I.tensorPushforwardSubschemeHom_unit,← Category.assoc,← Category.assoc] at e
  have k : (i ≫ (ρ_ B.obj).inv) ≫ B.obj ◁ I.toPushforwardSubscheme = 0 := by
    apply (cancel_mono (I.tensorPushforwardSubschemeHom B.obj)).mp
    rw [zero_comp]
    exact e
  have q := I.shortExact_tensor_toPushforwardSubscheme B.obj
  obtain ⟨a,t⟩ := KernelFork.IsLimit.lift' q.fIsKernel (i ≫ (ρ_ B.obj).inv) k
  change a ≫ B.obj ◁ I.sheafι = i ≫ (ρ_ B.obj).inv at t
  exact ⟨a,by rw [includeIdeal,← Category.assoc,t,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩

theorem fibre_of_subline {i : D.obj ⟶ V} {π : V ⟶ M.obj} {w : i ≫ π = 0}
    (d : (ShortComplex.mk _ _ w).ShortExact)
    (I : X.IdealSheafData) {x : X} (hx : x ∈ I.support) :
    (Scheme.Modules.pullback I.subschemeι).map i ≠ 0 := by
  intro r
  let L := (InvertibleSheaf.toFiniteLocallyFree X).obj D
  let N := (InvertibleSheaf.toFiniteLocallyFree X).obj M
  have a : Scheme.Modules.isFiniteLocallyFree X V :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact d L.property N.property
  let B : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X := ⟨V,a⟩
  obtain ⟨f,y⟩ := through_ideal B I i r
  obtain ⟨_,⟨c,rfl⟩,h,_⟩ := Opens.isBasis_iff_nbhd.mp
    (saturated_cover (D:=D) (M:=M) d M) (show x ∈ (⊤ : X.Opens) from trivial)
  have u : V.IsQuasicoherent := (Scheme.Modules.isQuasicoherent X).prop_X₂_of_shortExact d
    inferInstance inferInstance
  have e : (1 : Γ(X,c.domain)) ∈ I.ideal ⟨c.domain,c.affine⟩ := by
    have k : c.pair.coord false (c.pair false) = 1 := c.pair.repr_self_apply false false
    have l : (includeIdeal V I).app c.domain (f.app c.domain c.line.section₀) = c.pair false :=
      (congrArg (fun j : D.obj ⟶ V => j.app c.domain c.line.section₀) y).trans c.good.includes
    rw [← k,← l]
    exact ideal_read (T:=V) I c.affine (c.pair.coord false) (f.app c.domain c.line.section₀)
  have t : (1 : Γ(X,c.domain)) ∈ I.sections c.domain :=
    (I.sections_eq_ideal ⟨c.domain,c.affine⟩).symm ▸ e
  exact (I.one_mem_sections_iff_le_support_compl c.domain).mp t h hx

theorem slide_projection {i : T ⟶ V} {π : V ⟶ W} (w : i ≫ π = 0)
    (a : T ⟶ V) (t : K) :
    slide i a t ≫ π = a ≫ π := by
  rw [slide,Preadditive.add_comp,Category.assoc,globalSectionsSmul_naturality,
    ← Category.assoc,w,zero_comp,add_zero]

theorem free_of_projection {i : D.obj ⟶ V} {π : V ⟶ M.obj} {w : i ≫ π = 0}
    (d : (ShortComplex.mk _ _ w).ShortExact) (a : D.obj ⟶ V)
    (I : X.IdealSheafData) {x : X} (hx : x ∈ I.support)
    (t : (Scheme.Modules.pullback I.subschemeι).map (a ≫ π) ≠ 0) :
    freeAtPoint I K i a := by
  refine ⟨fibre_of_subline (D:=D) (M:=M) d I hx,?_⟩
  intro y r
  apply t
  rw [← slide_projection w a y,Functor.map_comp,r,zero_comp]

def transverseAt (P : J.IsEffectiveCartier) (I : X.IdealSheafData) (q : V ⟶ W) : Prop :=
  ∃ (i a : (withPole P).obj ⟶ V) (L : InvertibleSheaf X) (π : V ⟶ L.obj) (w : i ≫ π = 0),
    (ShortComplex.mk _ _ w).ShortExact ∧
    (Scheme.Modules.pullback I.subschemeι).map (i ≫ q) = 0 ∧
    (Scheme.Modules.pullback I.subschemeι).map (a ≫ q) = 0 ∧
    (Scheme.Modules.pullback J.subschemeι).map (a ≫ π) ≠ 0

theorem transverse_directions [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    (τ : AtTrace (K:=K) J K) (x : RationalSection K J) (P : J.IsEffectiveCartier)
    (I : X.IdealSheafData) (j : 𝟙_ X.Modules ⟶ V) (q : V ⟶ M.obj)
    (r : transverseAt P I q) : hitsDirections (M:=M) τ P I j q := by
  obtain ⟨i,a,L,π,w,d,u,v,e⟩ := r
  exact directions_of_two (M:=M) τ P x I j q ⟨i,a,L,⟨π,w,d⟩,
    free_of_projection (D:=withPole P) (M:=L) d a J τ.centre_mem e,u,v⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
