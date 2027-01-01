import EPIPaperICommonFibreGeometricUpper
import EPIPaperICommonSymmetricFrameIso
import EPIPaperICommonSymmetricCorrespondence
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import EPIPaperICommonSymmetricAnySubline
import EPIPaperICommonSpecializationOrientedRow

/-! I, §7.5. Transport a subline test to the geometric generic fibre with the given determinant, marking and scalar twist. -/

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
/-! Transport a prescribed frame and the complete local weighted system through isomorphisms of both the rank-two bundle and the twisting sheaf. -/
open EPI.NativeSymmetricLineQuotient
variable {W L : X.Modules} [V.IsQuasicoherent] [W.IsQuasicoherent]
    {K : Type u} [Field K] [X.Over (Spec (.of K))]

def pairVia (b : Pair V U) (e : V ≅ W) : Pair W U :=
  b.map ((sectionsFunctor U).mapIso e).toLinearEquiv

def chartIso (e : V ≅ W) (t : T ≅ L) (m : ℕ) :
    (symPow V m ⊗ T) ≅ (symPow W m ⊗ L) :=
  (symTwist X m T).mapIso e ≪≫ (tensorLeft (symPow W m)).mapIso t

theorem coords_via (a : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    (e : V ≅ W) (t : T ≅ L) (s : Γ(symPow V m ⊗ T,⊤)) :
    coords a (pairVia b e) (l.via t) ((chartIso e t m).hom.app ⊤ s) =
    coords a b l s := by
  change coords _ _ _ ((symPow W m ◁ t.hom).app ⊤ ((project e.hom m T).app ⊤ s)) = _
  rw [coordinates_outside t.hom a _ _ l rfl]
  exact match_coords e.hom (fun _ => rfl) a l s

theorem chart_via (a : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U) (I : X.IdealSheafData)
    (e : V ≅ W) (t : T ≅ L) (w : ℕ → ℕ) (m : ℕ) :
    Module.finrank K (chartSpace K a (pairVia b e) (l.via t) I w m) =
    Module.finrank K (chartSpace K a b l I w m) := by
  let J := chartIso e t m
  let f := LinearEquiv.ofBijective (linear K J.hom)
    ((sectionsFunctor (⊤ : X.Opens)).mapIso J).toLinearEquiv.bijective
  have h : chartSpace K a (pairVia b e) (l.via t) I w m =
      (chartSpace K a b l I w m).map f.toLinearMap := by
    ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    have k : f x ∈ chartSpace K a (pairVia b e) (l.via t) I w m ↔
        x ∈ chartSpace K a b l I w m := by
      rw [mem_chartSpace,mem_chartSpace]
      change coords _ _ _ ((chartIso e t m).hom.app ⊤ x) ∈ _ ↔ _
      rw [coords_via]
    refine k.trans ⟨fun hx => ⟨x,hx,rfl⟩,?_⟩
    rintro ⟨z,hz,he⟩
    exact f.injective he ▸ hz
  rw [h,← (f.submoduleMap _).finrank_eq]
end

section
/-! A horizontal section remains a genuine section with its scheme-theoretic kernel. The global extension pulls back exactly along a flat map. -/
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData
variable {A B : Scheme.{u}} {a : X ⟶ A} {b : Y ⟶ B} {c : B ⟶ A}
    (H : IsPullback g b a c)

include H in
theorem pullback_mark [IsSeparated a] (σ : A ⟶ X) (h : σ ≫ a = 𝟙 _) :
    ∃ p : B ⟶ Y, p ≫ b = 𝟙 _ ∧ p ≫ g = c ≫ σ ∧ p.ker = σ.ker.comap g := by
  have r : (c ≫ σ) ≫ a = 𝟙 _ ≫ c := by simp [h]
  let p := H.lift _ _ r
  have t : p ≫ b = 𝟙 _ := H.lift_snd _ _ _
  have u : p ≫ g = c ≫ σ := H.lift_fst _ _ _
  have v : IsPullback (p ≫ b) c c (σ ≫ a) := by rw [t,h]; exact IsPullback.of_id_fst
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id h
  exact ⟨p,t,u,ker_eq_comap_of_isPullback σ (v.of_right u H.flip)⟩

def rowOn [Flat g] {J L : X.Modules} (R : EPI.ExtRow J L) :
    EPI.ExtRow ((pullback g).obj J) ((pullback g).obj L) where
  E := (pullback g).obj R.E
  i := (pullback g).map R.i
  p := (pullback g).map R.p
  w := (R.sc.map (pullback g)).zero
  short := R.short.map_of_exact (pullback g)

def lineOn (D : InvertibleSheaf X) : InvertibleSheaf Y :=
  (InvertibleSheaf.pullback g).obj D

def determinantOn {D N M : InvertibleSheaf X} (e : D.obj ⊗ N.obj ≅ M.obj) :
    (lineOn g D).obj ⊗ (lineOn g N).obj ≅ (lineOn g M).obj :=
  Functor.Monoidal.μIso (pullback g) D.obj N.obj ≪≫ (pullback g).mapIso e
end

section
/-! For an actual global line subbundle, the weighted rank is unchanged after any field extension. -/
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of L))] [CompactSpace X] [QuasiSeparatedSpace X]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
include H
open TauCeti.AlgebraicGeometry
variable [V.IsQuasicoherent] {D N : InvertibleSheaf X}
    {j : D.obj ⟶ V} {q : V ⟶ N.obj} {z : j ≫ q = 0}
    [IsSeparated (X ↘ Spec (.of K))] (σ : Spec (.of K) ⟶ X)
    (s : σ ≫ (X ↘ Spec (.of K)) = 𝟙 _) (cart : σ.ker.IsEffectiveCartier)
    (r : (ShortComplex.mk j q z).ShortExact) {w : ℕ → ℕ} (h : Monotone w)
include s cart r h

set_option maxRecDepth 4500 in
theorem scalar_weighted (A : InvertibleSheaf X) (m : ℕ) :
    Module.finrank L (fibreWeighted g L j q σ.ker w m A.obj) =
      Module.finrank K (actualSaturatedWeightedSections (K:=K) j q σ.ker w m A.obj) := by
  obtain ⟨U,a,u,_,⟨l⟩,_,b,v⟩ := cartier_chart (T:=A.obj) σ r cart
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  let k := a.preimage g
  obtain ⟨c,y⟩ := pair_fibre g a k b
  have p := covered_mark σ s u
  have p' : ((σ.ker.comap g).support : Set Y) ⊆ g ⁻¹ᵁ U := by
    rw [Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage]
    exact Set.preimage_mono p
  have t := (chart_base_change g H a k b c y l σ.ker w m).2
  rw [chartSpace_of_adapted K a b l σ.ker w v p h,
    chartSpace_of_adapted L k c (l.onPreimage g) _ w (Adapted.fibre g v y) p' h] at t
  exact t
end

section
/-! The two actual maps to the trait family used for a geometric generic test are flat. Marking ideals pull back scheme-theoretically. -/
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))

open scoped nonZeroDivisors

include H in
theorem flat_generic : Flat g := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat L (PowerSeries K)⁰))
  exact MorphismProperty.of_isPullback H.flip inferInstance

theorem flat_extension {K L : Type u} [Field K] [Field L] [Algebra K L]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of L))]
    (G : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) : Flat g := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K L))
  exact MorphismProperty.of_isPullback G.flip inferInstance
end

section
/-! For a genuine family subline produce the independent upper bound on the actual geometric generic curve with the pulled-back determinant, twist and marked point. -/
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
variable {Z : Scheme.{u}} {F : Type u} [Field F] [Algebra L F] [Z.Over (Spec (.of F))]
    (π : Z ⟶ Y) (G : IsPullback π (Z ↘ Spec (.of F)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L F))))
open Presented
variable {D N M : InvertibleSheaf X}
    (s : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _) (cart : σ.ker.IsEffectiveCartier)
include G H H₀ s cart

set_option maxRecDepth 5500 in
theorem geometric_subline (R : EPI.ExtRow D.obj N.obj)
    (δ : D.obj ⊗ N.obj ≅ M.obj) (A : InvertibleSheaf X) :
    let _ := line_row_qc D N R
    ∃ p : Spec (.of F) ⟶ Z, p ≫ (Z ↘ Spec (.of F)) = 𝟙 _ ∧
      p.ker = (σ.ker.comap g).comap π ∧
      ∀ (w : ℕ → ℕ), Monotone w → ∀ m,
        anyBound F (lineOn π (lineOn g M)) p.ker w m (lineOn π (lineOn g A))
          (Module.finrank K (fibreWeighted i K R.i R.p σ.ker w m A.obj)) := by
  intro qc
  have : Flat g := flat_generic g H
  have : Flat π := flat_extension π G
  have : IsProper (Y ↘ Spec (.of L)) := MorphismProperty.of_isPullback H inferInstance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of L))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of L))
  obtain ⟨t,ht,_,ut⟩ := pullback_mark g H σ s
  obtain ⟨p,hp,_,up⟩ := pullback_mark π G t ht
  have ct : t.ker.IsEffectiveCartier := by rw [ut]; exact cart.comap g
  let B := lineOn g D
  let C' := lineOn g N
  let S : EPI.ExtRow B.obj C'.obj := rowOn g R
  have hq := line_row_qc B C' S
  let d := determinantOn g (D:=D) (N:=N) (M:=M) δ
  refine ⟨p,hp,by rw [up,ut],?_⟩
  intro w h m
  refine ⟨lineOn π B,lineOn π C',rowOn π S,⟨determinantOn π (D:=B) (N:=C') (M:=lineOn g M) d⟩,?_⟩
  have n := scalar_weighted π G (D:=B) (N:=C') t ht ct S.short h (lineOn g A) m
  have a := (weighted_upper g H H₀ (D:=D) (W:=N) σ s cart R.short h A m).2.2
  rw [up]
  refine n.le.trans ?_
  rw [ut]
  exact a
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
