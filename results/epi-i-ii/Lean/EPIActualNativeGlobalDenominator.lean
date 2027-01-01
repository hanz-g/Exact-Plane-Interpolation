import EPIActualNativeDenseGluing
import EPIActualNativeFiniteFrameDenominator

/-! A native line's sections on D(r) have actual global numerators
after multiplying by a power of r on an integral compact scheme.
No local finite presentation, (co)homology, or formal completion
library is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open EPI.ActualOpenDualFrame EPI.ActualNativeDenseGluing EPI.ActualNativeFrameDenominator
open scoped AlgebraicGeometry

namespace EPI.ActualNativeGlobalDenominator
universe u
variable {X : Scheme.{u}}

private theorem scalar_restrict_top (r : Γ(X,⊤)) {V U : X.Opens} (i : V ⟶ U) :
    X.presheaf.map i.op (X.presheaf.map U.leTop.op r) = X.presheaf.map V.leTop.op r :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp U.leTop.op i.op) r).symm.trans
    (congrArg (fun f : V ⟶ ⊤ => X.presheaf.map f.op r)
      (Subsingleton.elim (i ≫ U.leTop) V.leTop))

/-- A common scalar denominator on the actual dense basic open
is obtained from a finite actual framed affine cover. -/
theorem exists_actual_global_numerator [IsIntegral X] [CompactSpace X]
    (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (r : Γ(X,⊤)) (hD : ((X.basicOpen r : X.Opens) : Set X).Nonempty)
    (s : Γ(M,X.basicOpen r)) :
    ∃ (N : ℕ) (a : Γ(M,⊤)), M.presheaf.map (X.basicOpen r).leTop.op a =
      (X.presheaf.map (X.basicOpen r).leTop.op r)^N • s := by
  classical
  have e₀ (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      Nonempty ((show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ≅
        M.restrict U.ι) := by
    obtain ⟨W,_,hxW,⟨eW⟩⟩ := hM ⊤ x (Opens.mem_top x)
    obtain ⟨U,hUa,hxU,hUW⟩ := exists_isAffineOpen_mem_and_subset hxW
    exact ⟨U,hUa,hxU,⟨restrictNativeFrame M (homOfLE hUW) eW⟩⟩
  choose U hUa hxU e using e₀
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover (fun x : X => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hxU x⟩)
  let V (i : T) := U i.val
  have hCov : (⊤ : X.Opens) ≤ ⨆ i : T, V i := by
    intro x _
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨y,hy⟩,hxy⟩
  obtain ⟨N,a,ha⟩ := exists_common_pow_clearing_framed_affines M V
    (fun i => hUa i.val) (fun i => Classical.choice (e i.val)) r s
  let D := X.basicOpen r
  let rD : Γ(X,D) := X.presheaf.map D.leTop.op r
  let sD : Γ(M,D) := rD^N • s
  have hA (i : T) :
      M.presheaf.map (homOfLE (inf_le_left : V i ⊓ D ≤ V i)).op (a i) =
        M.presheaf.map (homOfLE (inf_le_right : V i ⊓ D ≤ D)).op sD := by
    let f : Γ(X,V i) := X.presheaf.map (V i).leTop.op r
    let E := X.basicOpen f
    have hE : E = V i ⊓ D := X.basicOpen_res r (V i).leTop.op
    let P (W : X.Opens) : Prop := ∀ (hV : W ≤ V i) (hD : W ≤ D),
      M.presheaf.map (homOfLE hV).op (a i) =
        M.presheaf.map (homOfLE hD).op sD
    have hP : P E := by
      intro hV hED
      let j : E ⟶ V i := homOfLE hV
      let k : E ⟶ D := homOfLE hED
      have he : X.presheaf.map j.op f = X.presheaf.map k.op rD :=
        (scalar_restrict_top r j).trans (scalar_restrict_top r k).symm
      have ha' : M.presheaf.map j.op (a i) =
          (X.presheaf.map j.op f)^N • M.presheaf.map k.op s := ha i
      have hPow : X.presheaf.map k.op (rD^N) = (X.presheaf.map k.op rD)^N :=
        map_pow (X.presheaf.map k.op).hom rD N
      exact ha'.trans ((congrArg (fun c : Γ(X,E) => c^N • M.presheaf.map k.op s) he).trans
        ((congrArg (fun c : Γ(X,E) => c • M.presheaf.map k.op s) hPow.symm).trans
          (M.map_smul k (rD^N) s).symm))
    exact (show P (V i ⊓ D) from hE ▸ hP) inf_le_left inf_le_right
  obtain ⟨b,hb⟩ := exists_global_of_agreeing_on_dense_open M hM D hD V hCov sD a hA
  exact ⟨N,b,hb⟩

end EPI.ActualNativeGlobalDenominator
