import EPIPaperICommonSpecialScalarRank

/-! I, §7.5. Compare the actual jets on a geometric generic fibre in a single chosen lift, simultaneously for all degrees and weights. -/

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
/-! Tensor comparison for actual global sections of a quasi-coherent sheaf after extension of the field. -/
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of L))] [CompactSpace X] [QuasiSeparatedSpace X]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
include H

set_option maxRecDepth 3500 in
theorem scalar_sections (V : X.Modules) [V.IsQuasicoherent] :
    ∃ F : L ⊗[K] Γ(V,⊤) ≃ₗ[L] Γ((pullback g).obj V,⊤),
      ∀ s, F (1 ⊗ₜ[K] s) = g.pullbackSections V ⊤ s := by
  let N := (pullback g).obj V
  let : Algebra K Γ(X,⊤) :=
    ((X.baseRingToStructurePresheaf K).app (op ⊤)).hom.toAlgebra
  let : Algebra L Γ(Y,g ⁻¹ᵁ ⊤) :=
    ((Y.baseRingToStructurePresheaf L).app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  have : IsScalarTower K Γ(X,⊤) Γ(V,⊤) :=
    .of_algebraMap_smul fun r x =>
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul K X V r x).symm
  let : Module L Γ(N,g ⁻¹ᵁ ⊤) := globalSectionsBaseModule L Y N
  have : IsScalarTower L Γ(Y,g ⁻¹ᵁ ⊤) Γ(N,g ⁻¹ᵁ ⊤) :=
    .of_algebraMap_smul fun r x =>
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul L Y N r x).symm
  let : Module K Γ(N,g ⁻¹ᵁ ⊤) := Module.compHom _ (algebraMap K L)
  have : IsScalarTower K L Γ(N,g ⁻¹ᵁ ⊤) := .of_algebraMap_smul fun _ _ => rfl
  let f : Γ(V,⊤) →ₗ[K] Γ(N,g ⁻¹ᵁ ⊤) := g.pullbackSectionsBaseLinear V ⊤ H.toCommSq
  have h : IsBaseChange L f :=
    g.isBaseChange_pullbackSections_of_isQuasiSeparated V H isCompact_univ isQuasiSeparated_univ
  refine ⟨h.equiv,fun s => ?_⟩
  exact (h.equiv_tmul 1 s).trans (one_smul L (f s))
end

section
/-! The canonical tensor comparison on the intrinsic twisted symmetric power sends each section to its actual fibre restriction. -/
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of L))] [CompactSpace X] [QuasiSeparatedSpace X]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
include H
variable [V.IsQuasicoherent] [T.IsQuasicoherent]

set_option maxRecDepth 4000 in
theorem scalar_twisted (V T : X.Modules) [V.IsQuasicoherent] [T.IsQuasicoherent] (m : ℕ) :
    ∃ F : L ⊗[K] Γ(symPow V m ⊗ T,⊤) ≃ₗ[L]
      Γ(symPow ((pullback g).obj V) m ⊗ (pullback g).obj T,⊤),
      ∀ s, F (1 ⊗ₜ[K] s) = fibreSection g s := by
  obtain ⟨a,h⟩ := scalar_sections g H (symPow V m ⊗ T)
  refine ⟨a.trans (fibreEquiv g L V T m),?_⟩
  intro s
  rw [LinearEquiv.trans_apply,h,fibreEquiv_apply]
end

section
/-! Weighted sections for a chosen local direction commute with arbitrary field extensions. No finite degree, perfectness or smoothness assumption enters. -/
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of L))] [CompactSpace X] [QuasiSeparatedSpace X]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
include H
variable [V.IsQuasicoherent] [T.IsQuasicoherent]
open EPI.FastChain.Specialization

set_option maxRecDepth 4500 in
theorem chart_base_change (h : IsAffineOpen U) (k : IsAffineOpen (g ⁻¹ᵁ U))
    (b : Pair V U) (c : Pair ((pullback g).obj V) (g ⁻¹ᵁ U))
    (v : ∀ j, sectionMap g V U (b j) = c j)
    (l : LineFrame T U) (I : X.IdealSheafData) (w : ℕ → ℕ) (m : ℕ) :
    let P := chartSpace K h b l I w m
    let Q := chartSpace L k c (l.onPreimage g) (I.comap g) w m
    Q = Submodule.span L (fibreSection g '' (P : Set Γ(symPow V m ⊗ T,⊤))) ∧
    Module.finrank L Q = Module.finrank K P := by
  intro P Q
  let : Algebra K Γ(X,U) := ((X.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let : Algebra L Γ(Y,g ⁻¹ᵁ U) :=
    ((Y.baseRingToStructurePresheaf L).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
  let : Algebra Γ(X,U) Γ(Y,g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra K Γ(Y,g ⁻¹ᵁ U) :=
    ((g.app U).hom.comp (algebraMap K Γ(X,U))).toAlgebra
  have : IsScalarTower K Γ(X,U) Γ(Y,g ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower K L Γ(Y,g ⁻¹ᵁ U) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U H.toCommSq
  have A : Algebra.IsPushout K L Γ(X,U) Γ(Y,g ⁻¹ᵁ U) :=
    CommRingCat.isPushout_iff_isPushout.mp
      (Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H h)
  obtain ⟨F,hF⟩ := scalar_twisted g H V T m
  have eq : fibreSection g (V:=V) (T:=T) (m:=m) = fun s => F (1 ⊗ₜ[K] s) :=
    funext fun s => (hF s).symm
  rw [eq]
  refine EPI.FastChain.Specialization.scalar_rank A F (fun j : Fin (m+1) => (I.ideal ⟨U,h⟩)^w j.val)
    (Presented.coordinates K h b l m) (Presented.coordinates L k c (l.onPreimage g) m)
    ?_ P Q (fun _ => Iff.rfl) ?_
  · intro s j
    rw [hF]
    exact (congrFun (coords_fibre g h k b c v l s) j).symm
  intro s
  simp only [Ideal.map_pow]
  rw [show algebraMap Γ(X,U) Γ(Y,g ⁻¹ᵁ U) = (g.app U).hom by rfl]
  have t := Scheme.IdealSheafData.ideal_comap_of_le I g ⟨U,h⟩ ⟨g ⁻¹ᵁ U,k⟩ le_rfl
  simp only [Scheme.Hom.appLE_eq_app] at t
  rw [← t]
  exact Iff.rfl
end

section
/-! A single marked lift bounds all local weighted systems after any field extension of the generic fibre, including its algebraic closure. -/
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    [Flat (X ↘ Spec (.of (PowerSeries K)))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    (H₀ : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
variable [V.IsQuasicoherent] {w : ℕ → ℕ} {σ : Spec (.of (PowerSeries K)) ⟶ X}
variable {D N : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ N.obj} {z : j ≫ q = 0}
    (cart : σ.ker.IsEffectiveCartier) {W : C.Opens} {x : C}
    (hx : i x = σ (IsLocalRing.closedPoint (PowerSeries K))) (hw : x ∈ W)
    (s : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
include H H₀ s cart hx hw
variable {Z : Scheme.{u}} {F : Type u} [Field F] [Algebra L F] [Z.Over (Spec (.of F))]
    (π : Z ⟶ Y) (G : IsPullback π (Z ↘ Spec (.of F)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L F))))
include G

set_option maxRecDepth 5500 in
theorem geometric_upper (r : (ShortComplex.mk j q z).ShortExact) (A : InvertibleSheaf X)
    (a : IsAffineOpen W) (d : Pair ((pullback i).obj V) W)
    (e : LineFrame ((pullback i).obj A.obj) W) :
    ∃ (O : X.Opens) (R : TestChart g i σ V A.obj O)
      (k : IsAffineOpen (π ⁻¹ᵁ (g ⁻¹ᵁ O)))
      (c : Pair ((pullback π).obj ((pullback g).obj V)) (π ⁻¹ᵁ (g ⁻¹ᵁ O))),
      (∀ j, sectionMap π _ _ (R.c j) = c j) ∧
      ∀ (w : ℕ → ℕ) (m : ℕ),
        let P := chartSpace L R.k R.c (R.twist.onPreimage g) (σ.ker.comap g) w m
        let Q := chartSpace K a d e (σ.ker.comap i) w m
        let E := chartSpace F k c ((R.twist.onPreimage g).onPreimage π)
          ((σ.ker.comap g).comap π) w m
        Module.finrank F E = Module.finrank L P ∧ Module.finrank F E ≤ Module.finrank K Q := by
  have : IsProper (Y ↘ Spec (.of L)) := MorphismProperty.of_isPullback H inferInstance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of L))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of L))
  have : IsAffineHom π := MorphismProperty.of_isPullback G.flip inferInstance
  obtain ⟨O,R,_,_,_,b⟩ := chosen_upper g H H₀ (D:=D) (N:=N) cart hx hw s r A a d e
  let k := R.k.preimage π
  obtain ⟨c,v⟩ := pair_fibre π R.k k R.c
  refine ⟨O,R,k,c,v,?_⟩
  intro w m P Q E
  have u := (chart_base_change π G R.k k R.c c v (R.twist.onPreimage g)
    (σ.ker.comap g) w m).2
  exact ⟨u,u.le.trans (b w m).2.2⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
