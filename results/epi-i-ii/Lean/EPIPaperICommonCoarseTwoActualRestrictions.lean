import EPIPaperICommonOverlapRowsWithMark

/-! I, §7.5. A prescribed shear in the ordinary parameter gives the required frame for the actual closed fibre. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Restrictions of the two matrices and their shear are determined by the single ordinary parameter. -/
open CategoryTheory.Limits Overlap
variable {K : Type u} [Field K] {k : ℕ} {i : Y ⟶ X} {b : Y ⟶ Spec (.of K)}
    {F : Fin (k+1) → X.Modules} {a : IsoOn M (∏ᶜ F) U}
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
open Pole
variable {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {B : ∀ j, OnFibre i (F j) D.O}
    {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
open FirstRank (coordinate toMark end_units)
variable {W : Y.Opens} {j : W ⟶ D.O} {β : Γ(Y,W) →+* PowerSeries K}

variable {J L : Y.Opens} {u v : Fin 3 → ℤ} {N l : ℕ} (p : PivotPolys A.z u v N l)
    (t : J ≤ D.O) (s : L ≤ D.O)

abbrev parameterOn (A : Coordinate.Chart D) (t : J ≤ D.O) :=
  ordinaryParameter A (homOfLE t)

theorem parameter_below (h : L ≤ J) :
    (parameterOn A t).map (res h) = parameterOn A (h.trans t) :=
  ordinary_map (homOfLE h)

theorem below_unit (e : IsUnit ((parameterOn A t).φ Polynomial.X)) (h : L ≤ J) :
    IsUnit ((parameterOn A (h.trans t)).φ Polynomial.X) := by
  rw [← parameter_below]
  exact e.map (res h)

theorem restrict_marked (h : L ≤ J) :
    extendPair (res h) (p.markedMatrix (parameterOn A t)) =
      p.markedMatrix (parameterOn A (h.trans t)) := by
  rw [p.marked_map,parameter_below]

theorem restrict_matrix (e : IsUnit ((parameterOn A t).φ Polynomial.X)) (h : L ≤ J) :
    extendPair (res h) (p.matrix (parameterOn A t) e) =
      p.matrix (parameterOn A (h.trans t)) (below_unit t e h) := by
  rw [p.map_matrix]
  exact matrix_cast (parameter_below _ _)

theorem restrict_slide (e : IsUnit ((parameterOn A t).φ Polynomial.X)) (h : L ≤ J) :
    res h (p.offDiagonal (parameterOn A t) e) =
      p.offDiagonal (parameterOn A (h.trans t)) (below_unit t e h) := by
  have g {b c : Away A.z Γ(Y,L)} (f : b = c) {x : IsUnit (b.φ Polynomial.X)}
      {y : IsUnit (c.φ Polynomial.X)} : p.offDiagonal b x = p.offDiagonal c y := by
    subst c
    rfl
  exact (p.offDiagonal_map _ e _).trans (g (parameter_below t h))
end

section
/-! I, §7.5. The actual shear coefficient on the overlap intertwines both changes on every subopen. -/
open CategoryTheory.Limits Overlap
variable {K : Type u} [Field K] {k : ℕ} {i : Y ⟶ X} {b : Y ⟶ Spec (.of K)}
    {F : Fin (k+1) → X.Modules} {a : IsoOn M (∏ᶜ F) U}
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
open Pole
variable {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {B : ∀ j, OnFibre i (F j) D.O}
    {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
open FirstRank (coordinate toMark end_units)
variable {W : Y.Opens} {j : W ⟶ D.O} {β : Γ(Y,W) →+* PowerSeries K}

variable {J L : Y.Opens} {u v : Fin 3 → ℤ} {N l : ℕ} (p : PivotPolys A.z u v N l)
    (t : J ≤ D.O) (s : L ≤ D.O)
variable (e : IsUnit ((parameterOn A
  (inf_le_left : D.O ⊓ L ≤ D.O)).φ Polynomial.X))

def shearCoefficient : Γ(Y,J ⊓ L) :=
  p.offDiagonal (parameterOn A (inf_le_left.trans t : J ⊓ L ≤ D.O))
    (below_unit inf_le_left e (le_inf (inf_le_left.trans t) inf_le_right))

theorem on_intersection (d : ℕ) (w : W ≤ J) (q : W ≤ L) (x : Fin (d+1) → Γ(Y,W)) :
    act (extendPair (res w) (p.markedMatrix (parameterOn A t))) d
      (EPI.Incidence.Coble.TwoWeights.BinaryFrame.AffineParameters.shear (res (le_inf w q) (shearCoefficient p t e)) d x) =
    act (extendPair (res (le_inf (w.trans t) q))
      (p.matrix (parameterOn A inf_le_left) e)) d x := by
  rw [restrict_marked,restrict_matrix,shearCoefficient,restrict_slide]
  exact p.paste _ _ _
end

section
/-! I, §7.5. On the marked and unmarked opens the actual columns are now restrictions of one and the same basis. -/
open CategoryTheory.Limits Overlap
variable {K : Type u} [Field K] {k : ℕ} {i : Y ⟶ X} {b : Y ⟶ Spec (.of K)}
    {F : Fin (k+1) → X.Modules} {a : IsoOn M (∏ᶜ F) U}
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
open Pole
variable {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {B : ∀ j, OnFibre i (F j) D.O}
    {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
open FirstRank (coordinate toMark end_units)
variable {W : Y.Opens} {j : W ⟶ D.O} {β : Γ(Y,W) →+* PowerSeries K}

variable {J L : Y.Opens} {u v : Fin 3 → ℤ} {N l : ℕ} (p : PivotPolys A.z u v N l)
    (t : J ≤ D.O) (s : L ≤ D.O)
variable (e : IsUnit ((parameterOn A
  (inf_le_left : D.O ⊓ L ≤ D.O)).φ Polynomial.X))
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink LineFrame)
open FirstRank (reframe)
open LineCover (Frame)
variable {P₁ : Y.Modules} {F₀ : Fin (k+1) → Y.Modules} {a₀ : ∀ j, LineFrame (F₀ j) J}
    {c : Γ(Y,J ⊓ L)} (H : PowerCharts P₁ a₀ c) (b₀ : ∀ j, LineFrame (F₀ j) D.O)

abbrev pairAt := adaptedPair ((parameterOn A t).prod u) (p.lower (parameterOn A t))

theorem compare_on_ordinary (cov : D.O ≤ J ⊔ L)
    (gen : ∀ i, a₀ i = (b₀ i).restrict (homOfLE t)) (s₀ : c = shearCoefficient p t e) :
    ∃ G : Frame P₁ D.O (Fin (k+1)),
      (∀ i, shrink P₁ (homOfLE t) (G i) =
        reframe (V:=ModuleCat.of Γ(Y,J) (Bool → Γ(Y,J))) H.frame (std Γ(Y,J)) (pairAt p t) i) ∧
      (∀ i, act (p.matrix (parameterOn A inf_le_left) e) k
        (splitRow H.far b₀ inf_le_right inf_le_left
          (shrink P₁ (homOfLE inf_le_left) (G i))) = Pi.single i 1) := by
  have k₀ := H.common_frame b₀ t cov gen
    (x:=p.markedMatrix (parameterOn A t))
    (y:=p.matrix (parameterOn A inf_le_left) e)
    (pivot_left _ _ _) (pivot_right _ _ _) (pivot_left _ _ _) (pivot_right _ _ _)
  have v := k₀ (by
    intro W h l x
    rw [s₀]
    exact on_intersection p t e k h l x)
  obtain ⟨G,w,g⟩ := v
  exact ⟨G,fun i => H.marked_value _ _ _ _ (w i),g⟩
end

section
/-! I, §7.5. The prescribed shear suffices for both the exact restriction at the mark and the ordinary matrix identity. -/
open CategoryTheory.Limits Overlap
variable {K : Type u} [Field K] {k : ℕ} {i : Y ⟶ X} {b : Y ⟶ Spec (.of K)}
    {F : Fin (k+1) → X.Modules} {a : IsoOn M (∏ᶜ F) U}
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
open Pole
variable {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {B : ∀ j, OnFibre i (F j) D.O}
    {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
open FirstRank (coordinate toMark end_units)
variable {W : Y.Opens} {j : W ⟶ D.O} {β : Γ(Y,W) →+* PowerSeries K}

variable {J L : Y.Opens} {u v : Fin 3 → ℤ} {N l : ℕ} (p : PivotPolys A.z u v N l)
    (t : J ≤ D.O) (s : L ≤ D.O)
variable (e : IsUnit ((parameterOn A
  (inf_le_left : D.O ⊓ L ≤ D.O)).φ Polynomial.X))
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink LineFrame)
open FirstRank (reframe)
open LineCover (Frame)
variable {a₀ : ∀ j, LineFrame (F j) V} {c : Γ(X,V ⊓ U)}
    (H : PowerCharts M a₀ c) (B₀ : ∀ j, OnFibre i (F j) D.O)

theorem split_far (s : W ≤ D.O) (r : W ≤ i ⁻¹ᵁ U)
    (z : Γ((Scheme.Modules.pullback i).obj M,W)) :
    splitRow (pullMany i H.far) (fun j => (B₀ j).gen₀) r s z = farRow B₀ H.far s r z := rfl

theorem compare_on_fibre (w : i ⁻¹ᵁ V ≤ D.O)
    (h : IsUnit ((parameterOn A (inf_le_left : D.O ⊓ i ⁻¹ᵁ U ≤ D.O)).φ Polynomial.X))
    (cov : V ⊔ U = ⊤)
    (gen : ∀ j, pulledFrames i a₀ j = (B₀ j).gen₀.restrict (homOfLE w))
    (s₀ : i.app (V ⊓ U) c = shearCoefficient p w h) :
    ∃ G : Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1)),
      (∀ j, shrink _ (homOfLE w) (G j) =
        reframe (V:=ModuleCat.of Γ(Y,i ⁻¹ᵁ V) (Bool → Γ(Y,i ⁻¹ᵁ V)))
          (H.pull i).frame (std Γ(Y,i ⁻¹ᵁ V)) (pairAt p w) j) ∧
      WrittenFar A p B₀ H.far G := by
  have v : D.O ≤ i ⁻¹ᵁ V ⊔ i ⁻¹ᵁ U := by
    change D.O ≤ i ⁻¹ᵁ (V ⊔ U)
    rw [cov]
    exact le_top
  obtain ⟨G,q,r⟩ := compare_on_ordinary p w h (H.pull i) (fun j => (B₀ j).gen₀) v gen s₀
  refine ⟨G,q,WrittenFar.of_meet h ?_⟩
  exact fun j => r j
end

end
end EPI.FastChain.Coarse
