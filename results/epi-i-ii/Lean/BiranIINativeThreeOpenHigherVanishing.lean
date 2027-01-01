import TauCeti.AlgebraicGeometry.Cohomology.Basic
import Mathlib.Topology.Sheaves.MayerVietoris
import TauCeti.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda

/-! A genuine three-open derived-cohomology criterion. The input is
an explicit sum of actual restrictions to the triple intersection and
positive cohomology vanishing on the seven actual opens. The proof
uses naturality and exactness of two nested Mayer-Vietoris sequences.
No Cech group is identified with derived cohomology. -/
namespace BiranII.NativeThreeOpenHigherVanishing
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TauCeti.CategoryTheory
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_three_open_higher_zero_of_triple_sum
    {X : TopCat.{u}} (F : X.Sheaf AddCommGrpCat.{u})
    (U V W : Opens X)
    (hU : ∀ n : ℕ, Subsingleton (F.H' (n+1) U))
    (hV : ∀ n : ℕ, Subsingleton (F.H' (n+1) V))
    (hW : ∀ n : ℕ, Subsingleton (F.H' (n+1) W))
    (hUV : ∀ n : ℕ, Subsingleton (F.H' (n+1) (U ⊓ V)))
    (hUW : ∀ n : ℕ, Subsingleton (F.H' (n+1) (U ⊓ W)))
    (hVW : ∀ n : ℕ, Subsingleton (F.H' (n+1) (V ⊓ W)))
    (hUVW : ∀ n : ℕ, Subsingleton (F.H' (n+1) ((U ⊓ V) ⊓ W)))
    (hSplit : ∀ s : F.obj.obj (op ((U ⊓ V) ⊓ W)),
      ∃ (a : F.obj.obj (op (U ⊓ V))) (b : F.obj.obj (op (U ⊓ W)))
        (c : F.obj.obj (op (V ⊓ W))),
        F.obj.map (homOfLE (inf_le_left : (U ⊓ V) ⊓ W ≤ U ⊓ V)).op a +
          F.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
            (U ⊓ V) ⊓ W ≤ U ⊓ W)).op b +
          F.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
            (U ⊓ V) ⊓ W ≤ V ⊓ W)).op c = s) :
    ∀ q : ℕ, Subsingleton (F.H' (q+2) ((U ⊔ V) ⊔ W)) := by
  let A := U ⊔ V
  let B := (U ⊓ W) ⊔ (V ⊓ W)
  let T := (U ⊓ V) ⊓ W
  let C := A ⊔ W
  have h₁₂ : T ≤ U ⊓ W := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have h₁₃ : T ≤ V ⊓ W := le_inf (inf_le_left.trans inf_le_right) inf_le_right
  have hT : T = (U ⊓ W) ⊓ (V ⊓ W) :=
    le_antisymm (le_inf h₁₂ h₁₃)
      (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right))
  have hB : B = A ⊓ W := (inf_sup_right U V W).symm
  let S := Opens.mayerVietorisSquare U V
  let S' := Opens.mayerVietorisSquare'
    { X₁ := T
      X₂ := U ⊓ W
      X₃ := V ⊓ W
      X₄ := B
      f₁₂ := homOfLE h₁₂
      f₁₃ := homOfLE h₁₃
      f₂₄ := homOfLE le_sup_left
      f₃₄ := homOfLE le_sup_right
      fac := Subsingleton.elim _ _ } rfl hT
  let S'' := Opens.mayerVietorisSquare'
    { X₁ := B
      X₂ := A
      X₃ := W
      X₄ := C
      f₁₂ := homOfLE (hB.le.trans inf_le_left)
      f₁₃ := homOfLE (hB.le.trans inf_le_right)
      f₂₄ := homOfLE le_sup_left
      f₃₄ := homOfLE le_sup_right
      fac := Subsingleton.elim _ _ } rfl hB
  let φ : S'.toSquare ⟶ S.toSquare :=
    { τ₁ := homOfLE inf_le_left
      τ₂ := homOfLE inf_le_left
      τ₃ := homOfLE inf_le_left
      τ₄ := homOfLE (hB.le.trans inf_le_left)
      comm₁₂ := Subsingleton.elim _ _
      comm₁₃ := Subsingleton.elim _ _
      comm₂₄ := Subsingleton.elim _ _
      comm₃₄ := Subsingleton.elim _ _ }
  have hA (n : ℕ) : Subsingleton (F.H' (n+2) A) :=
    S.subsingleton_H'_X₄ F (n+1) (n+2) rfl (hUV n) (hU (n+1)) (hV (n+1))
  have hBhi (n : ℕ) : Subsingleton (F.H' (n+2) B) :=
    S'.subsingleton_H'_X₄ F (n+1) (n+2) rfl (hUVW n) (hUW (n+1)) (hVW (n+1))
  have h₂' : Function.Surjective (S'.δ F 0 1 (by decide)) :=
    (AddCommGrpCat.epi_iff_surjective _).mp (S'.epi_δ F 0 1 (by decide) (hUW 0) (hVW 0))
  have h₂'' : Function.Surjective (S''.δ F 1 2 (by decide)) :=
    (AddCommGrpCat.epi_iff_surjective _).mp (S''.epi_δ F 1 2 (by decide) (hA 0) (hW 1))
  have hKill' (b : F.H' 0 S'.X₂) (c : F.H' 0 S'.X₃) :
      S'.δ F 0 1 (by decide)
        ((F.cohomologyPresheaf 0).map S'.f₁₂.op b -
          (F.cohomologyPresheaf 0).map S'.f₁₃.op c) = 0 := by
    have h := ConcreteCategory.congr_hom (S'.fromBiprod_δ F 0 1 (by decide))
      ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨b,c⟩)
    change S'.δ F 0 1 (by decide)
      (S'.fromBiprod F 0 ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨b,c⟩)) = 0 at h
    have he := S'.fromBiprod_biprodIsoProd_inv_apply F b c
    exact (congrArg (fun s : F.H' 0 S'.X₁ => S'.δ F 0 1 (by decide) s) he).symm.trans h
  have hKill'' (a : F.H' 1 S''.X₂) :
      S''.δ F 1 2 (by decide) ((F.cohomologyPresheaf 1).map S''.f₁₂.op a) = 0 := by
    have h := ConcreteCategory.congr_hom (S''.fromBiprod_δ F 1 2 (by decide))
      ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨a,(0 : F.H' 1 S''.X₃)⟩)
    change S''.δ F 1 2 (by decide)
      (S''.fromBiprod F 1 ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨a,(0 : F.H' 1 S''.X₃)⟩)) = 0 at h
    have he := S''.fromBiprod_biprodIsoProd_inv_apply F a (0 : F.H' 1 S''.X₃)
    have hh : S''.fromBiprod F 1 ((AddCommGrpCat.biprodIsoProd _ _).inv
        ⟨a,(0 : F.H' 1 S''.X₃)⟩) =
        (F.cohomologyPresheaf 1).map S''.f₁₂.op a := he.trans
      ((congrArg (fun s : F.H' 1 S''.X₁ => (F.cohomologyPresheaf 1).map S''.f₁₂.op a - s)
        ((F.cohomologyPresheaf 1).map S''.f₁₃.op).hom.map_zero).trans (sub_zero _))
    exact (congrArg (fun s : F.H' 1 S''.X₁ => S''.δ F 1 2 (by decide) s) hh).symm.trans h
  have hZero2 : Subsingleton (F.H' 2 C) := by
    have hz (x : F.H' 2 C) : x = 0 := by
      obtain ⟨z,hz⟩ := h₂'' x
      obtain ⟨t,ht⟩ := h₂' z
      let e (D : Opens X) := cohomologyZeroSectionsEquiv F D
      obtain ⟨a,b,c,hs⟩ := hSplit (e S'.X₁ t)
      let a' : F.H' 0 S.X₁ := (e S.X₁).symm a
      let b' : F.H' 0 S'.X₂ := (e S'.X₂).symm b
      let c' : F.H' 0 S'.X₃ := (e S'.X₃).symm c
      let ra : F.H' 0 S'.X₁ := (F.cohomologyPresheaf 0).map φ.τ₁.op a'
      let rb : F.H' 0 S'.X₁ := (F.cohomologyPresheaf 0).map S'.f₁₂.op b'
      let rc : F.H' 0 S'.X₁ := (F.cohomologyPresheaf 0).map S'.f₁₃.op c'
      have ha : e S'.X₁ ra = F.obj.map φ.τ₁.op a :=
        (cohomologyZeroSectionsEquiv_naturality_left F φ.τ₁ a').trans
          (congrArg (fun s : F.obj.obj (op S.X₁) => F.obj.map φ.τ₁.op s)
            ((e S.X₁).apply_symm_apply a))
      have hb : e S'.X₁ rb = F.obj.map S'.f₁₂.op b :=
        (cohomologyZeroSectionsEquiv_naturality_left F S'.f₁₂ b').trans
          (congrArg (fun s : F.obj.obj (op S'.X₂) => F.obj.map S'.f₁₂.op s)
            ((e S'.X₂).apply_symm_apply b))
      have hc : e S'.X₁ rc = F.obj.map S'.f₁₃.op c :=
        (cohomologyZeroSectionsEquiv_naturality_left F S'.f₁₃ c').trans
          (congrArg (fun s : F.obj.obj (op S'.X₃) => F.obj.map S'.f₁₃.op s)
            ((e S'.X₃).apply_symm_apply c))
      have hLift : ra + rb + rc = t := (e S'.X₁).injective (calc
        e S'.X₁ (ra + rb + rc) = e S'.X₁ ra + e S'.X₁ rb + e S'.X₁ rc :=
          ((e S'.X₁).map_add (ra + rb) rc).trans
            (congrArg (fun s => s + e S'.X₁ rc) ((e S'.X₁).map_add ra rb))
        _ = F.obj.map φ.τ₁.op a + F.obj.map S'.f₁₂.op b + F.obj.map S'.f₁₃.op c :=
          congrArg₂ (· + ·) (congrArg₂ (· + ·) ha hb) hc
        _ = e S'.X₁ t := hs)
      have hDiff : rb - (F.cohomologyPresheaf 0).map S'.f₁₃.op (-c') = rb + rc :=
        (congrArg (fun s : F.H' 0 S'.X₁ => rb - s)
          (((F.cohomologyPresheaf 0).map S'.f₁₃.op).hom.map_neg c')).trans
          (sub_neg_eq_add rb rc)
      have hKillPlus : S'.δ F 0 1 (by decide) (rb + rc) = 0 :=
        (congrArg (fun s : F.H' 0 S'.X₁ => S'.δ F 0 1 (by decide) s) hDiff).symm.trans
          (hKill' b' (-c'))
      have hNat := ConcreteCategory.congr_hom (S.δ_naturality_left F φ 0 1 (by decide)) a'
      change (F.cohomologyPresheaf 1).map φ.τ₄.op (S.δ F 0 1 (by decide) a') =
        S'.δ F 0 1 (by decide) ((F.cohomologyPresheaf 0).map φ.τ₁.op a') at hNat
      let z' : F.H' 1 S'.X₄ := z
      have hzt0 : z' = S'.δ F 0 1 (by decide) t := ht.symm
      have hzt1 : S'.δ F 0 1 (by decide) t =
          S'.δ F 0 1 (by decide) (ra + (rb + rc)) :=
        congrArg (fun s : F.H' 0 S'.X₁ => S'.δ F 0 1 (by decide) s)
          (hLift.symm.trans (add_assoc ra rb rc))
      have hzt2 : S'.δ F 0 1 (by decide) (ra + (rb + rc)) =
          S'.δ F 0 1 (by decide) ra + S'.δ F 0 1 (by decide) (rb + rc) :=
        (S'.δ F 0 1 (by decide)).hom.map_add ra (rb + rc)
      have hzt3 : S'.δ F 0 1 (by decide) ra + S'.δ F 0 1 (by decide) (rb + rc) =
          S'.δ F 0 1 (by decide) ra :=
        (congrArg (fun s : F.H' 1 S'.X₄ => S'.δ F 0 1 (by decide) ra + s) hKillPlus).trans
          (add_zero _)
      have hzt4 : S'.δ F 0 1 (by decide) ra =
          (F.cohomologyPresheaf 1).map φ.τ₄.op (S.δ F 0 1 (by decide) a') := hNat.symm
      have hzt : z = (F.cohomologyPresheaf 1).map φ.τ₄.op (S.δ F 0 1 (by decide) a') :=
        hzt0.trans (hzt1.trans (hzt2.trans (hzt3.trans hzt4)))
      exact (hz.symm.trans
        (congrArg (fun s : F.H' 1 S''.X₁ => S''.δ F 1 2 (by decide) s) hzt)).trans
          (hKill'' (S.δ F 0 1 (by decide) a'))
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  intro q
  cases q with
  | zero => exact hZero2
  | succ q =>
    exact S''.subsingleton_H'_X₄ F (q+2) (q+3) rfl (hBhi q) (hA (q+1)) (hW (q+2))

end
end BiranII.NativeThreeOpenHigherVanishing
