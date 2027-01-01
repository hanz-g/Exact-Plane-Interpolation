import EPIPaperICommonFibreCartierOrders
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import EPIPaperICommonSymmetricCofinal

/-! I, A. A single adapted chart suffices. An integral section weighted on the generic fibre is weighted on every affine base change. -/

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
/-! A single adapted chart detects the global weighted system. There is no need to prove exactness of a pulled back sequence on all opens. -/
variable {D W : X.Modules} {j : D ⟶ V} {q : V ⟶ W}
    {e : LineFrame D U} {b : Pair V U}
variable {O : X.Opens} [V.IsQuasicoherent]

theorem Adapted.shrink (a : Adapted j q e b) (f : O ⟶ U)
    (h : IsAffineOpen U) (k : IsAffineOpen O) :
    ∃ c : Pair V O, Adapted j q (e.restrict f) c := by
  let : Algebra Γ(X,U) Γ(X,O) := (baseMap f).toAlgebra
  let : Module Γ(X,U) Γ(V,O) := Module.compHom _ (algebraMap Γ(X,U) Γ(X,O))
  have : IsScalarTower Γ(X,U) Γ(X,O) Γ(V,O) := .of_algebraMap_smul fun _ _ => rfl
  have d := V.isBaseChange_sectionsRestrictionLinearMap h k f.le (fun _ => rfl)
  let b₀ : Module.Basis Bool Γ(X,U) Γ(V,U) := b
  let c₀ : Module.Basis Bool Γ(X,O) Γ(V,O) := d.basis b₀
  let c : Pair V O := c₀
  have bc (i : Bool) : V.presheaf.map f.op (b i) = c i := (d.basis_apply b₀ i).symm
  obtain ⟨y,hy⟩ := a.projects
  have z : q.app U (b false) = 0 := a.kernel.ge (Submodule.subset_span rfl)
  refine ⟨c,adapted_of_basis (y.restrict f) ?_ ?_ ?_⟩
  · exact (Hom.naturality_apply j f e.section₀).trans (by rw [a.includes,bc])
  · rw [← bc]
    exact (Hom.naturality_apply q f (b false)).trans (by rw [z,map_zero])
  rw [← bc]
  exact (Hom.naturality_apply q f (b true)).trans (congrArg (W.presheaf.map f.op) hy)

theorem allowed_chart (h : IsAffineOpen U) (a : Adapted j q e b) (l : LineFrame T U)
    (I : X.IdealSheafData) (p : (I.support : Set X) ⊆ U) {w : ℕ → ℕ}
    (d : Monotone w) (s : Γ(symPow V m ⊗ T,⊤)) :
    Allowed j q I w s ↔ coords h b l s ∈ flag (I.ideal ⟨U,h⟩) w m := by
  refine ⟨fun v => v U h e b a l,?_⟩
  intro g₀ P k e' b' t' l' i
  apply local_power I k _ _
  intro x hx xo
  obtain ⟨r,r',eq,v⟩ := exists_basicOpen_le_affine_inter h k x ⟨p hx,xo⟩
  let B := X.basicOpen r
  have k₀ : IsAffineOpen B := h.basicOpen r
  let f : B ⟶ U := homOfLE (X.basicOpen_le r)
  let f' : B ⟶ P := homOfLE (show X.basicOpen r ≤ P by rw [eq]; exact X.basicOpen_le _)
  obtain ⟨b₀,t₀⟩ := a.shrink f h k₀
  have y := (restrict_test f h k₀ a t₀ l (l.restrict f) I d s).mpr (restrict_flag I f h k₀ g₀)
  have y' := (restrict_test f' k k₀ t' t₀ l' (l.restrict f) I d s).mp y
  exact ⟨B,k₀,f',v,y' i⟩
end

section
/-! Carry a global weighted section to any fibre with affine preimage of the testing chart. Neither a principal ideal nor a flat map is needed. -/
variable {D W : X.Modules} {j : D ⟶ V} {q : V ⟶ W}
    {e : LineFrame D U} {b : Pair V U}
variable [V.IsQuasicoherent] {I : X.IdealSheafData} {w : ℕ → ℕ}

theorem flag_on_fibre (h : IsAffineOpen U) (k : IsAffineOpen (g ⁻¹ᵁ U))
    {v : Fin (m+1) → Γ(X,U)} (z : v ∈ flag (I.ideal ⟨U,h⟩) w m) :
    (g.app U).hom ∘ v ∈ flag ((I.comap g).ideal ⟨g ⁻¹ᵁ U,k⟩) w m := by
  rw [Scheme.IdealSheafData.ideal_comap_of_le I g ⟨U,h⟩ _ le_rfl]
  simp only [Scheme.Hom.appLE_eq_app]
  intro i
  have b₀ := Ideal.mem_map_of_mem (g.app U).hom (z i)
  change _ ∈ ((I.ideal ⟨U,h⟩)^w i.val).map (g.app U).hom at b₀
  rw [Ideal.map_pow] at b₀
  exact b₀

set_option maxRecDepth 3200 in
theorem Allowed.fibre (h : IsAffineOpen U) (k : IsAffineOpen (g ⁻¹ᵁ U))
    (a : Adapted j q e b) (l : LineFrame T U) (p : (I.support : Set X) ⊆ U)
    (d : Monotone w) {s : Γ(symPow V m ⊗ T,⊤)} (z : Allowed j q I w s) :
    Allowed ((pullback g).map j) ((pullback g).map q) (I.comap g) w (fibreSection g s) := by
  obtain ⟨c,bc⟩ := pair_fibre g h k b
  have t : ((I.comap g).support : Set Y) ⊆ g ⁻¹ᵁ U := by
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
    exact Set.preimage_mono p
  apply (allowed_chart k (Adapted.fibre g a bc) (l.onPreimage g) _ t d _).mpr
  rw [coords_fibre g h k b c bc]
  exact flag_on_fibre g h k (z U h e b a l)
end

section
/-! The weighted global condition on an integral section is equivalent to its generic test. One Cartier chart suffices. -/
variable {D W : X.Modules} {j : D ⟶ V} {q : V ⟶ W}
    {e : LineFrame D U} {b : Pair V U}
variable [V.IsQuasicoherent]
open scoped nonZeroDivisors
variable {A L : Type u} [CommRing A] [IsDomain A] [Field L]
  [Algebra A L] [IsFractionRing A L] [X.Over (Spec (.of A))] [Y.Over (Spec (.of L))]
  {t : Γ(X,U)} {w : ℕ → ℕ}
  (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of A))
    (Spec.map (CommRingCat.ofHom (algebraMap A L))))
variable [IsSeparated (X ↘ Spec (.of A))]
  (σ : Spec (.of A) ⟶ X) (sσ : σ ≫ (X ↘ Spec (.of A)) = 𝟙 _)
  (inside : ⊤ ≤ σ ⁻¹ᵁ U)
include sσ inside

omit [IsDomain A] in
theorem covered_mark : (σ.ker.support : Set X) ⊆ U := by
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id sσ
  rw [Scheme.Hom.support_ker,σ.isClosedEmbedding.isClosed_range.closure_eq]
  rintro _ ⟨x,rfl⟩
  exact inside (show x ∈ (⊤ : (Spec (.of A)).Opens) from trivial)

include H in
set_option maxRecDepth 3500 in
theorem allowed_generic_iff (h : IsAffineOpen U) (cart : σ.ker.IsEffectiveCartier)
    (ht : σ.ker.ideal ⟨U,h⟩ = Ideal.span {t})
    (a : Adapted j q e b) (l : LineFrame T U) (d : Monotone w)
    (s : Γ(symPow V m ⊗ T,⊤)) :
    Allowed ((pullback g).map j) ((pullback g).map q) (σ.ker.comap g) w (fibreSection g s) ↔
      Allowed j q σ.ker w s := by
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id sσ
  have p := covered_mark σ sσ inside
  have k := h.preimage g
  refine ⟨fun z => ?_,fun z => Allowed.fibre g h k a l p d z⟩
  apply (allowed_chart h a l _ p d s).mpr
  apply descend_flag g H h (section_saturated σ sσ inside h cart ht)
  rw [ht,Ideal.map_span,Set.image_singleton]
  exact generic_flag g h k ht a l s z
end

section
/-! Over a local base an adapted affine chart containing the entire Cartier section exists for every extension of line bundles. -/
open TauCeti.AlgebraicGeometry
variable {D W : X.Modules} {j : D ⟶ V} {q : V ⟶ W} {z : j ≫ q = 0}
  [hd : SheafOfModules.isInvertible X D] [hw : SheafOfModules.isInvertible X W]
  [hl : SheafOfModules.isInvertible X T]
  {A : Type u} [CommRing A] [IsLocalRing A] (σ : Spec (.of A) ⟶ X)

include hd hw hl in
theorem cartier_chart (a : (ShortComplex.mk j q z).ShortExact)
    (cart : σ.ker.IsEffectiveCartier) :
    ∃ (U : X.Opens) (h : IsAffineOpen U), ⊤ ≤ σ ⁻¹ᵁ U ∧
      (∃ t, σ.ker.ideal ⟨U,h⟩ = Ideal.span {t}) ∧ Nonempty (LineFrame T U) ∧
      ∃ (e : LineFrame D U) (b : Pair V U), Adapted j q e b := by
  let x := σ (IsLocalRing.closedPoint A)
  obtain ⟨P,hp,⟨l⟩⟩ := line_around (X:=X) ⟨T,hl⟩ x
  obtain ⟨G,hg,⟨e⟩⟩ := line_around (X:=X) ⟨D,hd⟩ x
  obtain ⟨Q,hq,⟨r⟩⟩ := line_around (X:=X) ⟨W,hw⟩ x
  obtain ⟨U,k,hx,t,_,ht⟩ := cart.exists_eq_span_singleton_le ((P ⊓ G) ⊓ Q) (x:=x) ⟨⟨hp,hg⟩,hq⟩
  let e₀ : LineFrame D U.val := e.restrict (homOfLE (k.trans (inf_le_left.trans inf_le_right)))
  let r₀ : LineFrame W U.val := r.restrict (homOfLE (k.trans inf_le_right))
  refine ⟨U.val,U.property,(Scheme.preimage_eq_top_of_closedPoint_mem σ hx).ge,⟨t,ht⟩,?_,e₀,?_⟩
  · exact ⟨l.restrict (homOfLE (k.trans (inf_le_left.trans inf_le_left)))⟩
  exact adapted_exists a U.property e₀ r₀
end

section
/-! A monotone weighted test satisfied generically by a section of an extension of line bundles specializes over any affine base change. -/
open TauCeti.AlgebraicGeometry
variable {D W : X.Modules} {j : D ⟶ V} {q : V ⟶ W} {z : j ≫ q = 0}
  [hd : SheafOfModules.isInvertible X D] [hw : SheafOfModules.isInvertible X W]
  [hl : SheafOfModules.isInvertible X T]
  {A : Type u} [CommRing A] [IsLocalRing A] (σ : Spec (.of A) ⟶ X)
variable [IsDomain A] [X.Over (Spec (.of A))] [IsSeparated (X ↘ Spec (.of A))]
  {L : Type u} [Field L] [Algebra A L] [IsFractionRing A L] [Y.Over (Spec (.of L))]
  [V.IsQuasicoherent] (sσ : σ ≫ (X ↘ Spec (.of A)) = 𝟙 _)
  (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of A))
    (Spec.map (CommRingCat.ofHom (algebraMap A L))))
  {w : ℕ → ℕ}
include hd hw hl sσ H

set_option maxRecDepth 3400 in
theorem specialize_weighted {C : Scheme.{u}} (i : C ⟶ X) [IsAffineHom i]
    (a : (ShortComplex.mk j q z).ShortExact) (cart : σ.ker.IsEffectiveCartier)
    (d : Monotone w) {s : Γ(symPow V m ⊗ T,⊤)}
    (v : Allowed ((pullback g).map j) ((pullback g).map q) (σ.ker.comap g) w
      (fibreSection g s)) :
    Allowed ((pullback i).map j) ((pullback i).map q) (σ.ker.comap i) w
      (fibreSection i s) := by
  obtain ⟨U,h,k,⟨t,ht⟩,⟨l⟩,e,b,u⟩ := cartier_chart (T:=T) σ a cart
  have r := (allowed_generic_iff g H σ sσ k h cart ht u l d s).mp v
  exact Allowed.fibre i h (h.preimage i) u l (covered_mark σ sσ k) d r
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
