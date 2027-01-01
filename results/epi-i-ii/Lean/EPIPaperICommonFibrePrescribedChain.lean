import EPIPaperICommonFibreGeometricSubline
import EPIPaperICommonSpecializationOrientedRow
import EPIPaperICommonFibreFastBound

/-! I, §§6–7. A prescribed subline on the closed curve and four branch readings give a genuine geometric generic bound in the equal-weight test. -/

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
/-! Transport an adapted binary frame back through an isomorphism of rows, retaining both generators. -/
variable {D D' W W' V' : X.Modules} {j : D ⟶ V} {q : V ⟶ W}
    {j' : D' ⟶ V'} {q' : V' ⟶ W'}
    {a : LineFrame D U} {b : Pair V U}
    (x : D' ≅ D) (e : V' ≅ V) (y : W' ≅ W)
    (i : j' ≫ e.hom = x.hom ≫ j) (r : e.hom ≫ q = q' ≫ y.hom)
include i r

theorem Adapted.back (k : Adapted j q a b) :
    Adapted j' q' (a.via x.symm) (pairVia b e.symm) := by
  have l : x.inv ≫ j' = j ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc,i,x.inv_hom_id_assoc,Category.assoc,e.inv_hom_id,Category.comp_id]
  have t : e.inv ≫ q' = q ≫ y.inv := by
    apply (cancel_mono y.hom).mp
    rw [Category.assoc,← r,e.inv_hom_id_assoc,Category.assoc,y.inv_hom_id,Category.comp_id]
  have h : q.app U (b false) = 0 := k.kernel.ge (Submodule.subset_span rfl)
  obtain ⟨w,hw⟩ := k.projects
  refine adapted_of_basis (w.via y.symm) ?_ ?_ ?_
  · change (x.inv ≫ j').app U a.section₀ = e.inv.app U (b false)
    rw [l,Hom.comp_app,ConcreteCategory.comp_apply,k.includes]
  · change (e.inv ≫ q').app U (b false) = 0
    rw [t]
    exact (congrArg (y.inv.app U) h).trans (map_zero _)
  change (e.inv ≫ q').app U (b true) = y.inv.app U w.section₀
  rw [t]
  exact congrArg (y.inv.app U) hw
end

section
/-! An agreement of the chosen subline modulo the required power on just the closed chart identifies the entire special weighted dimension. -/
variable {D D' W W' V' : X.Modules} {j : D ⟶ V} {q : V ⟶ W}
    {j' : D' ⟶ V'} {q' : V' ⟶ W'}
    {a : LineFrame D U} {b : Pair V U}
    (x : D' ≅ D) (e : V' ≅ V) (y : W' ≅ W)
    (i : j' ≫ e.hom = x.hom ≫ j) (r : e.hom ≫ q = q' ≫ y.hom)
variable {T' : X.Modules} [V.IsQuasicoherent] [V'.IsQuasicoherent]
    (t : T' ≅ T) {K : Type u} [Field K] [X.Over (Spec (.of K))]
include i r t

set_option maxRecDepth 4600 in
theorem readback (k : Adapted j q a b) (l : LineFrame T U) (h : IsAffineOpen U)
    (d : Pair V U) (I : X.IdealSheafData) (u : (I.support : Set X) ⊆ U)
    {w : ℕ → ℕ} {n : ℕ} (hw : Monotone w) (step : ∀ j, w (j+1) ≤ w j + n)
    (z : d.repr (j.app U a.section₀) true ∈ (I.ideal ⟨U,h⟩)^n) (m : ℕ) :
    Module.finrank K (actualSaturatedWeightedSections (K:=K) j' q' I w m T') =
    Module.finrank K (chartSpace K h d l I w m) := by
  have v := Adapted.back x e y i r k
  rw [← chartSpace_of_adapted K h _ (l.via t.symm) _ _ v u hw,chart_via]
  rw [k.includes] at z
  have he : chartSpace K h b l I w m = chartSpace K h d l I w m := by
    ext s
    exact same_flag h l _ hw step z s
  rw [he]
end

section
/-! Lift only a closed subline in the prescribed direction. One lifted extension controls all profiles and all degrees after any extension of the generic field. -/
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
variable {D M A : InvertibleSheaf X}
    (s : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _) (cart : σ.ker.IsEffectiveCartier)
include G H H₀ s cart
open EPI.FastChain.Specialization
variable [C.IsProjectiveOver K] (hc : topologicalKrullDim C < (2 : ℕ))
    {B N : InvertibleSheaf C} (R : EPI.ExtRow B.obj N.obj)
    (x : (pullback i).obj D.obj ≅ B.obj)
    (ε : (_root_.SheafOfModules.exteriorPower C.sheaf 2).obj R.E ≅ (pullback i).obj M.obj)
    {Tw : C.Modules} (tA : (pullback i).obj A.obj ≅ Tw)
    {O : C.Opens} (h : IsAffineOpen O)
    (a : LineFrame B.obj O) (v : LineFrame N.obj O)
    (l : LineFrame Tw O) (d : Pair R.E O)
    (u : ((σ.ker.comap i).support : Set C) ⊆ O)
    (dir : d.repr (R.i.app O a.section₀) true ∈ ((σ.ker.comap i).ideal ⟨O,h⟩)^3)
include hc x ε tA v u dir

set_option maxRecDepth 6600 in
theorem prescribed_subline :
    let _ := line_row_qc B N R
    ∃ p : Spec (.of F) ⟶ Z, p ≫ (Z ↘ Spec (.of F)) = 𝟙 _ ∧
      p.ker = (σ.ker.comap g).comap π ∧
      ∀ (w : ℕ → ℕ), Monotone w → (∀ j, w (j+1) ≤ w j + 3) → ∀ m,
        anyBound F (lineOn π (lineOn g M)) p.ker w m (lineOn π (lineOn g A))
          (Module.finrank K (chartSpace K h d l (σ.ker.comap i) w m)) := by
  intro qc
  obtain ⟨S,y,E,hi,hp,_⟩ := lift_with_determinant H₀ hc D M (D:=B) (E:=N) x ε R.short
  have := line_row_qc D (quotientLine D M) S
  obtain ⟨p,hp₀,hp₁,k⟩ := geometric_subline g H H₀ π G (D:=D) (N:=quotientLine D M)
    (M:=M) s cart S (quotient_pair D M) A
  obtain ⟨b,hb⟩ := adapted_exists R.short h a v
  refine ⟨p,hp₀,hp₁,fun w hw step m => ?_⟩
  have e := readback (K:=K) x E y hi hp tA hb l h d _ u hw step dir m
  rw [← e]
  exact k w hw m
end

section
/-! The four closed branch readings and a prescribed subline suffice for the saturated test on the geometric generic curve. -/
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
variable {D M A : InvertibleSheaf X}
    (s : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _) (cart : σ.ker.IsEffectiveCartier)
include G H H₀ s cart
open EPI.FastChain.Specialization
variable [C.IsProjectiveOver K] (hc : topologicalKrullDim C < (2 : ℕ))
    {B N : InvertibleSheaf C} (R : EPI.ExtRow B.obj N.obj)
    (x : (pullback i).obj D.obj ≅ B.obj)
    (ε : (_root_.SheafOfModules.exteriorPower C.sheaf 2).obj R.E ≅ (pullback i).obj M.obj)
    {Tw : C.Modules} (tA : (pullback i).obj A.obj ≅ Tw)
    {O : C.Opens} (h : IsAffineOpen O)
    (a : LineFrame B.obj O) (v : LineFrame N.obj O)
    (l : LineFrame Tw O) (d : Pair R.E O)
    (u : ((σ.ker.comap i).support : Set C) ⊆ O)
    (dir : d.repr (R.i.app O a.section₀) true ∈ ((σ.ker.comap i).ideal ⟨O,h⟩)^3)
include hc x ε tA v u dir
open EPI.FastChain.EqualRay EPI.Incidence.Coble.ActualTail
variable {r n : ℕ} {t : EPI.Moment.Rotation.Model r n}
  {S : Subdivision t} {z : Fin 3 → K} {E : ℤ}
attribute [local instance] openAlgebra

set_option maxRecDepth 6200 in
theorem prescribed_chain [IsDomain Γ(C,O)]
    (b : Pair R.E O) (φ : Polynomial K →ₐ[K] Γ(C,O)) (c : Γ(C,O)ˣ)
    (ht : φ Polynomial.X ≠ 0) (hn : ¬ IsUnit (φ Polynomial.X))
    (he : (σ.ker.comap i).ideal ⟨O,h⟩ = Ideal.span {φ Polynomial.X})
    (hd : d.repr (b true - b false) true ∈ ((σ.ker.comap i).ideal ⟨O,h⟩)^3)
    (hz : Function.Injective z) (hz₀ : ∀ j, z j ≠ 0)
    (check : let _ := line_row_qc B N R
      ∀ f ∈ chartSpace K h d l (σ.ker.comap i) (EPI.FastChain.EqualRay.weight t) t.r.n,
        f ≠ 0 → (symPow R.E t.r.n ⊗ Tw).presheaf.map O.leTop.op f ≠ 0 ∧
        ∃ p : ℕ → Polynomial K, Branches.{u} S z E p ∧
          ∀ j : Fin (t.r.n+1), coords h b l f j = (c : Γ(C,O)) * φ (p j.val)) :
    ∃ p : Spec (.of F) ⟶ Z, p ≫ (Z ↘ Spec (.of F)) = 𝟙 _ ∧
      p.ker = (σ.ker.comap g).comap π ∧
      anyBound F (lineOn π (lineOn g M)) p.ker (EPI.FastChain.EqualRay.weight t)
        (t.a-1) (lineOn π (lineOn g A)) (Module.finrank K (Space t z E)) := by
  let _ := line_row_qc B N R
  obtain ⟨p,sp,k,Hb⟩ := prescribed_subline g H H₀ π G (D:=D) (M:=M) (A:=A)
    s cart hc R x ε tA h a v l d u dir
  have step := contact_three (actual_uniform_contact t.parameters)
  obtain ⟨D₁,N₁,R₁,e,y⟩ := Hb (EPI.FastChain.EqualRay.weight t) (mono_order _ _ _ _)
    (order_step step.le _ _) t.r.n
  have h₁ := (chart_dimension (S:=S) (E:=E) h b d l φ c ht hn _ he hd hz hz₀
    (chartSpace K h d l (σ.ker.comap i) (EPI.FastChain.EqualRay.weight t) t.r.n)
    (fun _ u₁ => u₁) check).2
  exact ⟨p,sp,k,D₁,N₁,R₁,e,le_trans y h₁⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
