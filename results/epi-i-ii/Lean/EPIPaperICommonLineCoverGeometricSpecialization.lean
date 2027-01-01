import EPIPaperICommonLineCoverSymmetricBound

/-! I, §7.5. From the marked comparison of coherent sheaves to the saturated count on any geometric generic fibre. Transport the conclusion along isomorphisms of the determinant and twist. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped AlgebraicGeometry TensorProduct
universe u
variable {X Y C : Scheme.{u}} {U : X.Opens} {V : X.Modules}
    {m : ℕ} {w : ℕ → ℕ} {g : Y ⟶ X} {i : C ⟶ X}

section
/-! Convert an affine chart bound for an actual generic extension to a global bound over any field extension. The ideal need only be supported in the chart. -/
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of L))] [CompactSpace X] [QuasiSeparatedSpace X]
    (G : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    {D N M : InvertibleSheaf X} (R : EPI.ExtRow D.obj N.obj) [R.E.IsQuasicoherent]
    {l : LineFrame D.obj U}
attribute [local instance] openAlgebra
include G

set_option maxRecDepth 4600 in
theorem extend_chart (δ : D.obj ⊗ N.obj ≅ M.obj)
    (T : InvertibleSheaf X) (h : IsAffineOpen U) (b : Pair R.E U)
    (hD : Adapted R.i R.p l b) (t : LineFrame T.obj U)
    (I : X.IdealSheafData) (p : (I.support : Set X) ⊆ U) (hw : Monotone w) {r : ℕ}
    (hr : Module.finrank K (chartSpace K h b t I w m) ≤ r) :
    anyBound L (lineOn g M) (I.comap g) w m (lineOn g T) r := by
  have : Flat g := flat_extension g G
  have : IsAffineHom g := MorphismProperty.of_isPullback G.flip inferInstance
  let k := h.preimage g
  obtain ⟨c,v⟩ := pair_fibre g h k b
  have p' : ((I.comap g).support : Set Y) ⊆ g ⁻¹ᵁ U := by
    rw [Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage]
    exact Set.preimage_mono p
  have e := (chart_base_change g G h k b c v t I w m).2
  rw [chartSpace_of_adapted L k c (t.onPreimage g) _ w (Adapted.fibre g hD v) p' hw] at e
  exact ⟨lineOn g D,lineOn g N,rowOn g R,⟨determinantOn g (D:=D) (N:=N) (M:=M) δ⟩,
    e.le.trans hr⟩
end

section
/-! The normalized rank bound on the actual geometric generic fibre, without a locally free coarse sheaf or a line subbundle at the two special nodes. -/
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    [C.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    [V.IsFinitePresentation]
    [Mono (V.globalSectionsSmul (baseRingToGlobalSections (PowerSeries K) X PowerSeries.X))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (a : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (b : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    {σ : Spec (.of (PowerSeries K)) ⟶ X} (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
    (inside : ⊤ ≤ σ ⁻¹ᵁ U) (cart : σ.ker.IsEffectiveCartier)
include a b sσ inside cart
open EqualRay
variable {d n : ℕ} {t : EPI.Moment.Rotation.Model d n} {z : Fin 3 → K} {E : ℤ}
    {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {ν : Z ⟶ C} [ν.IsOver (Spec (.of K))]
    {M : Z.Modules} {O O' : Z.Opens} {ρ : (pullback i).obj V ⟶ (pushforward ν).obj M}
    [Mono ρ] {j : ν ⁻¹ᵁ (i ⁻¹ᵁ U) ⟶ O} {A : AffineFrame K (Fin t.a) M O}
    {B : AffineFrame K (Fin t.a) M O'} [IsDomain Γ(C,i ⁻¹ᵁ U)]
    {φ : Polynomial K →+* Γ(C,i ⁻¹ᵁ U)} {c : Γ(C,i ⁻¹ᵁ U)ˣ}
    {W : ModuleCat.{u} Γ(C,i ⁻¹ᵁ U)} {P Q : Module.Basis Bool Γ(C,i ⁻¹ᵁ U) W}
attribute [local instance] openAlgebra
variable {Z' : Scheme.{u}} {F : Type u} [Field F] [Algebra L F] [Z'.Over (Spec (.of F))]
    (π : Z' ⟶ Y) (G : IsPullback π (Z' ↘ Spec (.of F)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L F))))
    {D' N M' : InvertibleSheaf Y} (R : EPI.ExtRow D'.obj N.obj) [R.E.IsQuasicoherent]
    {l₀ : LineFrame D'.obj (g ⁻¹ᵁ U)}
include G

set_option maxRecDepth 5900 in
theorem RelativeFrame.geometric_bound (D : RelativeFrame g i V U t.r.n)
    {x : Γ(X,U)} (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (h : Diagonal A B (orderDegree t E))
    (r : ScaledBasis ρ j A (markedFrame t D.closed P Q) φ
      (fun k => (c:Γ(C,i ⁻¹ᵁ U)) * φ (EPI.Moment.Line.clear t.a t.P z k.val)))
    (hx : φ Polynomial.X ≠ 0) (hu : ¬ IsUnit (φ Polynomial.X))
    (he : (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩ = Ideal.span {φ Polynomial.X})
    (hd : Q.repr (P true - P false) true ∈ ((σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩)^3)
    (δ : D'.obj ⊗ N.obj ≅ M'.obj) (T : InvertibleSheaf Y)
    (d₁ : Pair R.E (g ⁻¹ᵁ U)) (v : Adapted R.i R.p l₀ d₁)
    (l : LineFrame T.obj (g ⁻¹ᵁ U))
    (iso : (pullback g).obj V ≅ symPow R.E t.r.n ⊗ T.obj)
    (e : D.generic = binaryFrame D.gen d₁ l iso) :
    anyBound F (lineOn π M') ((σ.ker.comap g).comap π) (weight t)
      (t.a-1) (lineOn π T) (Module.finrank K (Space t z E)) := by
  have : IsProper (Y ↘ Spec (.of L)) := MorphismProperty.of_isPullback b inferInstance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of L))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of L))
  have p : ((σ.ker.comap g).support : Set Y) ⊆ g ⁻¹ᵁ U := by
    rw [Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage]
    exact Set.preimage_mono (covered_mark σ sσ inside)
  have k := RelativeFrame.chart_bound a b sσ inside cart D ht h r hx hu he hd d₁ l iso e
  exact extend_chart G (D:=D') (N:=N) (M:=M') R δ T D.gen d₁ v l _ p
    (EPI.Incidence.Coble.TwoWeights.mono_order _ _ _ _) k
end

section
/-! Transport the count and the subline conclusion through isomorphisms of the determinant and the twisting sheaf. No condition on the jet profile. -/
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} {M M' T T' : InvertibleSheaf X}

theorem count_eq (K : Type u) [Field K] [X.Over (Spec (.of K))]
    {D N : InvertibleSheaf X} (R : EPI.ExtRow D.obj N.obj) [R.E.IsQuasicoherent]
    {W W' : X.Modules} (e : W ≅ W') :
    count K R I w m W = count K R I w m W' := by
  let a := symPow R.E m ◁ᵢ e
  let f := globalEquiv K a
  apply LinearEquiv.finrank_eq
  apply f.ofSubmodules
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact weighted_twist (D:=D) (M:=N) (j:=R.i) (q:=R.p) (u₀:=w) (I:=I) (m:=m) e hx
  · intro y hy
    refine ⟨a.inv.app ⊤ y,?_,?_⟩
    · exact weighted_twist (D:=D) (M:=N) (j:=R.i) (q:=R.p) (u₀:=w) (I:=I) (m:=m) e.symm hy
    change (a.inv ≫ a.hom).app ⊤ y = _
    rw [Iso.inv_hom_id];rfl

theorem via_isos {r : ℕ} (h : anyBound K M I w m T r)
    (d : M.obj ≅ M'.obj) (l : T.obj ≅ T'.obj) : anyBound K M' I w m T' r := by
  obtain ⟨D,N,R,⟨e⟩,hr⟩ := h
  have := line_row_qc D N R
  refine ⟨D,N,R,⟨e ≪≫ d⟩,?_⟩
  change count K R I w m T'.obj ≤ r
  rw [← count_eq K (D:=D) (N:=N) R l]
  exact hr
end

end
end EPI.FastChain.LineCover
