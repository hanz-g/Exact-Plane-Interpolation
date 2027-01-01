import EPI.SeamSaturationClosure
import EPISchemeWeightedIdealSupport
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! Global ideal product from the genuine selected near charts.
The cover is proved: the off-centre open, the complement of the
total divisor, and one actual chart over every incident marked
centre together cover the whole official second blowup. No
assertion of global equality is inferred merely from the
local factorization at the selected centre. -/
namespace BiranII.NativeMarkedStrictProductGluing
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open EPI.SchemeWeightedIdealSupport
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

private theorem product_comap_one {X Z : Scheme.{u}} {ν : Type w}
    (T : Finset ν) (F : ν → X.IdealSheafData) (f : Z ⟶ X)
    (hTop : ∀ b ∈ T, (F b).comap f = ⊤) :
    ((∏ b ∈ T, F b).comap f) = ⊤ := by
  rw [comap_prod,← one_eq_top]
  apply Finset.prod_eq_one
  intro b hb
  exact (hTop b hb).trans one_eq_top.symm

/-- The index subset is the actual incidence roster for the old
divisor. Each incident chart covers the full fibre above the
same marked support, has the true strict/total factorization,
and excludes all foreign exceptional ideals. -/
theorem actual_marked_strict_product_glue
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] {ν : Type w} [Fintype ν]
    (K : ν → Y.IdealSheafData) (D : Y.IdealSheafData) (T : Finset ν)
    (hOwn : ∀ b ∈ T, D ≤ K b)
    (hOther : ∀ b, b ∉ T → Disjoint ((K b).support : Set Y) (D.support : Set Y))
    (hLocal : ∀ b ∈ T,
      let I : Y.IdealSheafData := ⨅ a, K a
      let β := I.blowupToBase
      let S := (I.blowupMap D.subschemeι).ker
      ∃ (Z : Scheme.{u}) (f : Z ⟶ I.blowup),
        IsOpenImmersion f ∧
        (∀ x : I.blowup, β x ∈ ((K b).support : Set Y) → x ∈ Set.range f) ∧
        (D.comap β).comap f = (S * (K b).comap β).comap f ∧
        (∀ a, a ≠ b → ((K a).comap β).comap f = ⊤)) :
    let I : Y.IdealSheafData := ⨅ a, K a
    let β := I.blowupToBase
    let S := (I.blowupMap D.subschemeι).ker
    D.comap β = S * ∏ b ∈ T, (K b).comap β := by
  classical
  intro I β S
  let X := I.blowup
  let L := D.comap β
  let E := I.comap β
  let F (b : ν) : X.IdealSheafData := (K b).comap β
  let U : X.Opens := E.support.compl
  let V : X.Opens := L.support.compl
  let P : X.IdealSheafData := ∏ b ∈ T, F b
  have hUtop : E.comap U.ι = ⊤ :=
    (comap_eq_top_iff E U.ι).mpr (Scheme.Opens.ι_preimage_self U)
  have hVtop : L.comap V.ι = ⊤ :=
    (comap_eq_top_iff L V.ι).mpr (Scheme.Opens.ι_preimage_self V)
  have hLS : L ≤ S := by
    have hS : S = (L.comap U.ι).map U.ι :=
      I.ker_blowupMap_subschemeι_eq_map_comap D
    rw [hS]
    exact (le_map_iff_comap_le).mpr le_rfl
  have hU (b : ν) : (F b).comap U.ι = ⊤ := by
    apply top_unique
    rw [← hUtop]
    exact comap_mono U.ι (comap_mono β (iInf_le K b))
  have hV (b : ν) (hb : b ∈ T) : (F b).comap V.ι = ⊤ := by
    apply top_unique
    rw [← hVtop]
    exact comap_mono V.ι (comap_mono β (hOwn b hb))
  have hSV : S.comap V.ι = ⊤ := by
    apply top_unique
    rw [← hVtop]
    exact comap_mono V.ι hLS
  have hSU : S.comap U.ι = L.comap U.ι :=
    I.comap_ker_blowupMap_subschemeι_compl_support_eq_comap D
  have hEqU : L.comap U.ι = (S*P).comap U.ι := by
    rw [comap_mul,hSU]
    rw [show P.comap U.ι = ⊤ from product_comap_one T F U.ι (fun b _ => hU b),
      ← one_eq_top,mul_one]
  have hEqV : L.comap V.ι = (S*P).comap V.ι := by
    rw [comap_mul,hSV,show P.comap V.ι = ⊤ from product_comap_one T F V.ι hV,
      hVtop,← one_eq_top,mul_one]
  have hLcl (b : ↥T) : ∃ (Z : Scheme.{u}) (f : Z ⟶ X),
        IsOpenImmersion f ∧
        (∀ x : X, β x ∈ ((K b.val).support : Set Y) → x ∈ Set.range f) ∧
        L.comap f = (S * F b.val).comap f ∧
        (∀ a, a ≠ b.val → (F a).comap f = ⊤) :=
    hLocal b.val b.property
  choose Z f hOpen hRange hProd hForeign using hLcl
  have hEqW (b : ↥T) : L.comap (f b) = (S*P).comap (f b) := by
    have hP : P.comap (f b) = (F b.val).comap (f b) := by
      change (∏ a ∈ T, F a).comap (f b) = _
      rw [comap_prod]
      apply Finset.prod_eq_single_of_mem b.val b.property
      intro a ha hab
      exact (hForeign b a hab).trans one_eq_top.symm
    exact (hProd b).trans ((comap_mul S (F b.val) (f b)).trans
      ((congrArg (fun N => S.comap (f b) * N) hP.symm).trans
        (comap_mul S P (f b)).symm))
  have hSupp (x : Y) (hx : x ∈ (I.support : Set Y)) :
      ∃ b : ν, x ∈ ((K b).support : Set Y) := by
    have hInf : iInf (fun i : ν => K i ^ (1 : ℕ)) = I := by
      change iInf (fun i : ν => K i ^ (1 : ℕ)) = iInf K
      apply congrArg (fun H : ν → Y.IdealSheafData => iInf H)
      funext i
      exact pow_one (K i)
    have hx' : x ∈ ((iInf (fun i : ν => K i ^ (1 : ℕ))).support : Set Y) :=
      (congrArg (fun L : Y.IdealSheafData => x ∈ (L.support : Set Y)) hInf).mpr hx
    have hRaw := support_iInf_powers K (fun _ : ν => (1 : ℕ))
    have h := (congrArg (fun C : Set Y => x ∈ C) hRaw).mp hx'
    obtain ⟨b,_,hb⟩ := h
    change x ∈ ((K b).support : Set Y) at hb
    exact ⟨b,hb⟩
  let W : Sum Bool (↥T) → Scheme.{u} := fun a =>
    match a with
    | Sum.inl false => U.toScheme
    | Sum.inl true => V.toScheme
    | Sum.inr b => Z b
  let g : (a : Sum Bool (↥T)) → W a ⟶ X := fun a =>
    match a with
    | Sum.inl false => U.ι
    | Sum.inl true => V.ι
    | Sum.inr b => f b
  have hImm (a : Sum Bool (↥T)) : IsOpenImmersion (g a) := by
    rcases a with a | b
    · cases a
      · exact inferInstanceAs (IsOpenImmersion U.ι)
      · exact inferInstanceAs (IsOpenImmersion V.ι)
    · exact hOpen b
  have hCov (x : X) : ∃ a, x ∈ Set.range (g a) := by
    by_cases hxU : x ∈ U
    · refine ⟨Sum.inl false,?_⟩
      change x ∈ Set.range U.ι
      rw [U.range_ι]
      exact hxU
    by_cases hxV : x ∈ V
    · refine ⟨Sum.inl true,?_⟩
      change x ∈ Set.range V.ι
      rw [V.range_ι]
      exact hxV
    have hxE : β x ∈ (I.support : Set Y) := by
      have hx : x ∈ (E.support : Set X) := not_not.mp (show ¬ x ∉ (E.support : Set X) from hxU)
      change x ∈ ((I.comap β).support : Set X) at hx
      rw [support_comap] at hx
      exact hx
    have hxD : β x ∈ (D.support : Set Y) := by
      have hx : x ∈ (L.support : Set X) := not_not.mp (show ¬ x ∉ (L.support : Set X) from hxV)
      change x ∈ ((D.comap β).support : Set X) at hx
      rw [support_comap] at hx
      exact hx
    obtain ⟨b,hb⟩ := hSupp (β x) hxE
    have hT : b ∈ T := by
      by_contra hN
      exact Set.disjoint_left.mp (hOther b hN) hb hxD
    exact ⟨Sum.inr ⟨b,hT⟩,hRange ⟨b,hT⟩ x hb⟩
  let cov : X.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion)
    (Sum Bool (↥T)) W g hCov hImm
  change L = S*P
  apply ext_of_comap_openCover cov
  intro a
  change L.comap (g a) = (S*P).comap (g a)
  rcases a with a | b
  · cases a
    · exact hEqU
    · exact hEqV
  · exact hEqW b

end
end BiranII.NativeMarkedStrictProductGluing
