import EPIPaperICommonOverlapOrdinaryProducts
import EPIPaperICommonOverlapProductFrames
import EPIPaperICommonSymmetricTriangularGraph
import EPIPaperIWeightedTransition

/-! I, §7.5. Corrected degree-d summands on the whole family. Glue their sum using the induced shear. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}
variable {P : X.Modules}

section
/-! I, §7.5. Integer powers of a framed coarse line, with the last factor kept arbitrary. -/
open EPI.FastChain.Coarse
variable (m : LineFrame M U) (n : LineFrame N U)

/-- Coarse product by d copies of M, retaining the last factor. -/
def repeated (M N : X.Modules) : ℕ → X.Modules
  | 0 => N
  | d+1 => product M (repeated M N d)

theorem repeated_finite [IsLocallyNoetherian X]
    [M.IsFinitePresentation] [N.IsFinitePresentation] (d : ℕ) :
    (repeated M N d).IsFinitePresentation := by
  induction d with
  | zero => exact ‹N.IsFinitePresentation›
  | succ d h => exact finite_product M (repeated M N d)

theorem repeated_regular (a : Regular N) (d : ℕ) : Regular (repeated M N d) := by
  induction d with
  | zero => exact a
  | succ d h => exact h.prod M

def repeatedFrame (m : LineFrame M U) (n : LineFrame N U) :
    ∀ d, LineFrame (repeated M N d) U
  | 0 => n
  | d+1 => prodFrame m (repeatedFrame m n d)

theorem repeated_restrict (i : W ⟶ U) (d : ℕ) :
    (repeatedFrame m n d).restrict i = repeatedFrame (m.restrict i) (n.restrict i) d := by
  induction d with
  | zero => rfl
  | succ d h =>
    exact (prodFrame_restrict m (repeatedFrame m n d) i).trans
      (congrArg (prodFrame (m.restrict i)) h)

theorem repeated_scale {a b : Γ(X,U)} {m' : LineFrame M U} {n' : LineFrame N U}
    (l : m'.section₀ = a • m.section₀) (r : n'.section₀ = b • n.section₀) (d : ℕ) :
    (repeatedFrame m' n' d).section₀ = (a^d * b) • (repeatedFrame m n d).section₀ := by
  induction d with
  | zero => rw [pow_zero,one_mul]; exact r
  | succ d h =>
    rw [pow_succ',mul_assoc]
    exact prodFrame_scale _ _ l h
end

section
/-! I, §7.5. All d+1 corrected columns, their finite presentation, restriction and change of frame. -/
open EPI.FastChain.Coarse
variable (m : LineFrame M U) (n : LineFrame N U)
open CategoryTheory.Limits
variable (t : LineFrame P U) (d : ℕ)

def columns (M N P : X.Modules) (d : ℕ) (j : Fin (d+1)) :=
  repeated M (repeated N P j.val) (d-j.val)

abbrev diagonal (M N P : X.Modules) (d : ℕ) := ∏ᶜ (columns M N P d)

theorem columns_finite [IsLocallyNoetherian X] [M.IsFinitePresentation]
    [N.IsFinitePresentation] [P.IsFinitePresentation] (j : Fin (d+1)) :
    (columns M N P d j).IsFinitePresentation := by
  have := repeated_finite (M:=N) (N:=P) j.val
  exact repeated_finite (M:=M) (N:=repeated N P j.val) _

theorem diagonal_finite [IsLocallyNoetherian X] [M.IsFinitePresentation]
    [N.IsFinitePresentation] [P.IsFinitePresentation] :
    (diagonal M N P d).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_product (columns_finite d)

theorem columns_regular (a : Regular P) (j : Fin (d+1)) :
    Regular (columns M N P d j) :=
  repeated_regular (M:=M) (repeated_regular (M:=N) a _) _

def columnFrame (j : Fin (d+1)) : LineFrame (columns M N P d j) U :=
  repeatedFrame m (repeatedFrame n t j.val) (d-j.val)

theorem column_restrict (i : W ⟶ U) (j : Fin (d+1)) :
    (columnFrame m n t d j).restrict i =
      columnFrame (m.restrict i) (n.restrict i) (t.restrict i) d j :=
  (repeated_restrict m _ i (d-j.val)).trans
    (congrArg (fun z => repeatedFrame (m.restrict i) z (d-j.val)) (repeated_restrict n t i j.val))

theorem column_scale {a b c : Γ(X,U)}
    {m' : LineFrame M U} {n' : LineFrame N U} {t' : LineFrame P U}
    (l : m'.section₀ = a • m.section₀) (r : n'.section₀ = b • n.section₀)
    (s : t'.section₀ = c • t.section₀) (j : Fin (d+1)) :
    (columnFrame m' n' t' d j).section₀ =
      (a^(d-j.val) * (b^j.val * c)) • (columnFrame m n t d j).section₀ :=
  repeated_scale m _ l (repeated_scale n t r s j.val) (d-j.val)
end

section
/-! I, §7.5. Column coordinates and inverse reconstruction commute with all restriction maps. -/
open CategoryTheory.Limits
variable [Fintype ι] {F : ι → X.Modules} (a : ∀ i, LineFrame (F i) U)

def writeAt (h : W ≤ U) :
    (ι → Γ(X,W)) ≃ₗ[Γ(X,W)] (sectionsFunctor W).obj (∏ᶜ F) :=
  assemble (fun i => (a i).restrict (homOfLE h))

theorem writeAt_comp (h : W ≤ U) (v : ι → Γ(X,W)) (i : ι) :
    components F W (writeAt a h v) i = v i • gen (a i) h :=
  congrFun ((components F W).apply_symm_apply _) i

theorem writeAt_res (h : W ≤ U) (j : V ⟶ W) (v : ι → Γ(X,W)) :
    shrink (∏ᶜ F) j (writeAt a h v) =
      writeAt a (j.le.trans h) (res j.le ∘ v) := by
  apply (components F V).injective
  funext i
  exact (component_shrink F (writeAt a h v) j i).trans
    ((congrArg (shrink (F i) j) (writeAt_comp a h v i)).trans
      ((gen_scale (a i) h j (v i)).trans
        (writeAt_comp a (j.le.trans h) (res j.le ∘ v) i).symm))

theorem readAt_res (h : W ≤ U) (j : V ⟶ W) (z : Γ(∏ᶜ F,W)) :
    (writeAt a (j.le.trans h)).symm (shrink (∏ᶜ F) j z) =
      res j.le ∘ (writeAt a h).symm z :=
  (writeAt a _).symm_apply_eq.mpr
    ((congrArg (shrink (∏ᶜ F) j) ((writeAt a h).apply_symm_apply z).symm).trans
      (writeAt_res a h j _))

theorem writeAt_self (v : ι → Γ(X,U)) : writeAt a le_rfl v = assemble a v := by
  have k : (fun i => (a i).restrict (homOfLE (le_refl U))) = a :=
    funext fun i => line_eq (gen_self (a i))
  exact congrArg (fun b => assemble (F:=F) b v) k
end

section
/-! I, §7.5. The one scalar transition acts on the entire corrected sum of powers. -/
open EPI.Incidence.Coble.TwoWeights (map_shift shift)
open AffineParameters
open CategoryTheory.Limits
variable {d : ℕ} {F : Fin (d+1) → X.Modules} (a : ∀ i, LineFrame (F i) U)

def slide {R : Type u} [CommRing R] (c : R) (d : ℕ) :
    (Fin (d+1) → R) ≃ₗ[R] Fin (d+1) → R where
  toLinearMap := AffineParameters.shear c d
  invFun := AffineParameters.shear (-c) d
  left_inv := shear_inverse _
  right_inv v := by
    have k := shear_inverse (-c) v
    rw [neg_neg] at k
    exact k

theorem slide_res {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : R) (v : Fin (d+1) → R) :
    φ ∘ (slide c d v) = slide (φ c) d (φ ∘ v) := by
  funext j
  change φ (shift 1 c v j) = shift 1 (φ c) (φ ∘ v) j
  rw [map_shift,map_one]

def shearOn (c : Γ(X,U)) : IsoOn (∏ᶜ F) (∏ᶜ F) U where
  app h := (writeAt a h).symm.trans ((slide (res h c) d).trans (writeAt a h))
  natural h j z := by
    let k := j.le.trans h
    refine Eq.trans ?_ (writeAt_res a h j _).symm
    apply congrArg (writeAt a k)
    refine Eq.trans ?_ (slide_res (res j.le) (res h c) _).symm
    exact congrArg₂ (fun r v => slide r d v) (trans h j.le c).symm (readAt_res a h j z)

theorem shearOn_coordinates (c : Γ(X,U)) (h : W ≤ U) (v : Fin (d+1) → Γ(X,W)) :
    (shearOn a c).app h (writeAt a h v) =
      writeAt a h (AffineParameters.shear (res h c) d v) :=
  congrArg (fun w => writeAt a h (AffineParameters.shear (res h c) d w)) ((writeAt a h).symm_apply_apply _)
end

section
/-! I, §7.5. Shear gluing over the two opens and its expression in the original frames. -/
open EPI.Incidence.Coble.TwoWeights (map_shift shift)
open AffineParameters
open CategoryTheory.Limits
variable {d : ℕ} {F : Fin (d+1) → X.Modules} (a : ∀ i, LineFrame (F i) U)

def powerChange (c : Γ(X,U ⊓ O)) : IsoOn (∏ᶜ F) (∏ᶜ F) (U ⊓ O) :=
  shearOn (fun j => (a j).restrict (homOfLE inf_le_left)) c

theorem writeAt_twice (u : O ≤ U) (h : W ≤ O) :
    writeAt (fun j => (a j).restrict (homOfLE u)) h = writeAt a (h.trans u) := by
  have e : (fun j => ((a j).restrict (homOfLE u)).restrict (homOfLE h)) =
      fun j => (a j).restrict (homOfLE (h.trans u)) :=
    funext fun j => line_eq (gen_shrink (a j) u (homOfLE h))
  exact congrArg (fun t => assemble (F:=F) t) e

theorem powerChange_apply (c : Γ(X,U ⊓ O)) (h : W ≤ U) (l : W ≤ O)
    (v : Fin (d+1) → Γ(X,W)) :
    (powerChange a c).app (le_inf h l) (writeAt a h v) =
      writeAt a h (AffineParameters.shear (res (le_inf h l) c) d v) := by
  have e := shearOn_coordinates
    (fun j => (a j).restrict (homOfLE (inf_le_left : U ⊓ O ≤ U))) c (le_inf h l) v
  rw [writeAt_twice] at e
  exact e

abbrev byColumns (c : Γ(X,U ⊓ O)) := glued (powerChange a c)

theorem byColumns_finite [∀ i, (F i).IsFinitePresentation]
    (c : Γ(X,U ⊓ O)) (v : U ⊔ O = ⊤) : (byColumns a c).IsFinitePresentation := by
  have : (∏ᶜ F).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_product fun _ => inferInstance
  exact glued_finite v _
end

end
end EPI.FastChain.Overlap
