import EPIPaperICommonFibreMarkedDifference

/-! I, §7.5. Simultaneous upper bounds on the original prescribed special chart for every symmetric degree and weight profile. -/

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
/-! A prescribed closed jet test can be read back on the original chart, even if the extension was lifted on a smaller neighbourhood. -/
variable [V.IsQuasicoherent] {O : X.Opens}
    (f : O ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen O)
    {b : Pair V U} {d : Pair V O} {l : LineFrame T U} {e : LineFrame T O}
    (v : ∀ j, d j = shrink V f (b j)) (u : e.section₀ = (l.restrict f).section₀)
include v u

set_option maxRecDepth 3500 in
theorem exact_coordinates (s : Γ(symPow V m ⊗ T,⊤)) :
    coords k d e s = baseMap f ∘ coords h b l s := by
  have t : e = l.restrict f := by
    generalize l.restrict f = L at *
    cases e
    cases L
    cases u
    rfl
  subst e
  let y := coords h b l s
  have a : homogeneousSubmoduleMapₛₗ (shrink V f) m (write b m y) =
      write d m (baseMap f ∘ y) := by
    apply Subtype.ext
    rw [map_val,← v,← v,write_val]
  apply (LinearEquiv.symm_apply_eq (localForm k d (l.restrict f) m)).mpr
  change _ = frame _ k (l.restrict f) m (write d m (baseMap f ∘ y))
  rw [← a,← restrict_frame f h k l]
  unfold y
  rw [reconstruct]
  exact (nested _ _ U.leTop f O.leTop).symm

theorem reflect_flag (I : X.IdealSheafData) (p : (I.support : Set X) ⊆ O)
    {w : ℕ → ℕ} {s : Γ(symPow V m ⊗ T,⊤)}
    (r : coords k d e s ∈ flag (I.ideal ⟨O,k⟩) w m) :
    coords h b l s ∈ flag (I.ideal ⟨U,h⟩) w m := by
  rw [exact_coordinates f h k v u] at r
  intro j
  exact local_power I h _ _ fun _ hx _ => ⟨O,k,f,p hx,r j⟩
end

section
/-! The genuine subspace of global sections satisfying a local jet condition in the specified binary basis. -/
variable [V.IsQuasicoherent] (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U) (I : X.IdealSheafData)
    (w : ℕ → ℕ)
attribute [local instance] openAlgebra

def chartSpace (m : ℕ) : Submodule K Γ(symPow V m ⊗ T,⊤) :=
  ((flag (I.ideal ⟨U,h⟩) w m).restrictScalars K).comap (Presented.coordinates K h b l m)

theorem mem_chartSpace {s : Γ(symPow V m ⊗ T,⊤)} :
    s ∈ chartSpace K h b l I w m ↔ coords h b l s ∈ flag (I.ideal ⟨U,h⟩) w m := Iff.rfl

theorem chartSpace_of_adapted {D N : X.Modules} {j : D ⟶ V} {q : V ⟶ N}
    {a : LineFrame D U} (r : Adapted j q a b) (p : (I.support : Set X) ⊆ U)
    (hw : Monotone w) (m : ℕ) :
    chartSpace K h b l I w m = actualSaturatedWeightedSections (K:=K) j q I w m T := by
  ext s
  exact (allowed_chart h r l I p hw s).symm
end

section
/-! The whole generic space defined by the test in the chosen lift is controlled on the originally prescribed closed chart. -/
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
variable (R : TestChart g i σ V T U) {W : C.Opens}
    (a : IsAffineOpen W) (f : i ⁻¹ᵁ U ⟶ W)
    {d : Pair ((pullback i).obj V) W} {e : LineFrame ((pullback i).obj T) W}
    (v : ∀ j, R.c₀ j = shrink ((pullback i).obj V) f (d j))
    (u : (R.twist.onPreimage i).section₀ = (e.restrict f).section₀)
include H H₀ v u

set_option maxRecDepth 5000 in
theorem TestChart.closed_limit (ft : isFiniteLocallyFree X (symPow V m ⊗ T)) (w : ℕ → ℕ) :
    let P := chartSpace L R.k R.c (R.twist.onPreimage g) (σ.ker.comap g) w m
    ∃ B : Submodule K Γ(symPow ((pullback i).obj V) m ⊗ (pullback i).obj T,⊤),
      (∀ y, y ∈ B ↔ ∃ s : Γ(symPow V m ⊗ T,⊤), fibreSection g s ∈ P ∧ fibreSection i s = y) ∧
      B ≤ chartSpace K a d e (σ.ker.comap i) w m ∧
      Module.Finite L P ∧ Module.finrank L P ≤ Module.finrank K B := by
  intro P
  obtain ⟨B,hB,b,n,r⟩ := TestChart.limit g H H₀ R ft P (w:=w) (fun _ h => h)
  refine ⟨B,hB,?_,n,r⟩
  have t : ((σ.ker.comap i).support : Set C) ⊆ i ⁻¹ᵁ U := by
    rw [Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage]
    exact Set.preimage_mono (covered_mark σ R.splits R.inside)
  exact fun y hy => reflect_flag f a R.k₀ v u _ t (b y hy)
end

section
/-! One choice of total frame gives upper semicontinuity simultaneously for every symmetric degree and every local weight profile. -/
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

set_option maxRecDepth 5300 in
theorem chosen_upper (r : (ShortComplex.mk j q z).ShortExact) (A : InvertibleSheaf X)
    (a : IsAffineOpen W) (d : Pair ((pullback i).obj V) W)
    (e : LineFrame ((pullback i).obj A.obj) W) :
    ∃ (O : X.Opens) (R : TestChart g i σ V A.obj O) (f : i ⁻¹ᵁ O ⟶ W),
      (∀ j, R.c₀ j = shrink ((pullback i).obj V) f (d j)) ∧
      (R.twist.onPreimage i).section₀ = (e.restrict f).section₀ ∧
      ∀ (w : ℕ → ℕ) (m : ℕ),
        let P := chartSpace L R.k R.c (R.twist.onPreimage g) (σ.ker.comap g) w m
        let Q := chartSpace K a d e (σ.ker.comap i) w m
        Module.Finite L P ∧ Module.Finite K Q ∧ Module.finrank L P ≤ Module.finrank K Q := by
  obtain ⟨O,R,f,v,u⟩ := chosen_mark g H H₀ cart hx hw s r a d e
  refine ⟨O,R,f,v,u,?_⟩
  intro w m P Q
  have ft := twist_vector_bundle (B:=D) (N:=N) r A m
  obtain ⟨_,_,b,n,k⟩ := TestChart.closed_limit g H H₀ R a f v u ft w
  have : IsProper (C ↘ Spec (.of K)) := MorphismProperty.of_isPullback H₀ inferInstance
  let M := symPow V m ⊗ A.obj
  have : M.IsLocallyFree := ft.1
  have : M.IsFinitePresentation := ft.2
  have t : isFiniteLocallyFree C ((pullback i).obj M) :=
    ⟨isLocallyFree_pullback i M,isFinitePresentation_pullback i M⟩
  have := finite_bundle_sections K t
  have := Module.Finite.equiv (fibreEquiv i K V A.obj m)
  have fq : Module.Finite K Q := inferInstance
  exact ⟨n,fq,k.trans (Submodule.finrank_mono b)⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
