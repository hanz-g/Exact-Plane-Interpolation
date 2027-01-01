import EPINativeSectionNaturality
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Restriction-difference surjectivity on the actual principal opens:
the three actual localizations share the same pulled denominator. No
arbitrary scalar actions occur in this comparison. -/
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace BiranII.NativePrincipalSignedDifference
universe u
set_option autoImplicit false

private theorem ring_read_twice {X : Scheme.{u}} {U V W : X.Opens}
    (i : U ⟶ V) (j : V ⟶ W) (s : Γ(X,W)) :
    X.presheaf.map i.op (X.presheaf.map j.op s) = X.presheaf.map (i ≫ j).op s :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp j.op i.op) s).symm

theorem native_ring_restriction_square
    {X : Scheme.{u}} {U V P Q : X.Opens}
    (i : V ⟶ U) (j : P ⟶ U) (l : Q ⟶ P) (r : Q ⟶ V)
    (a : Γ(X,U)) :
    X.presheaf.map l.op (X.presheaf.map j.op a) =
      X.presheaf.map r.op (X.presheaf.map i.op a) :=
  (ring_read_twice l j a).trans
    ((congrArg (fun k : Q ⟶ U => X.presheaf.map k.op a)
      (Subsingleton.elim (l ≫ j) (r ≫ i))).trans (ring_read_twice r i a).symm)

private theorem native_section_restriction_square
    {X : Scheme.{u}} (M : X.Modules) {U V P Q : X.Opens}
    (i : V ⟶ U) (j : P ⟶ U) (l : Q ⟶ P) (r : Q ⟶ V)
    (a : Γ(M,U)) :
    M.presheaf.map l.op (M.presheaf.map j.op a) =
      M.presheaf.map r.op (M.presheaf.map i.op a) :=
  (EPI.NativeSectionNaturality.restrict_comp M l j a).trans
    ((congrArg (fun k : Q ⟶ U => M.presheaf.map k.op a)
      (Subsingleton.elim (l ≫ j) (r ≫ i))).trans (EPI.NativeSectionNaturality.restrict_comp M r i a).symm)

theorem actual_native_principal_signed_difference
    {X : Scheme.{u}} (M : X.Modules) (U V W : X.Opens)
    (a : Γ(X,U)) (b : Γ(X,V)) (c : Γ(X,W))
    (l : W ⟶ U) (r : W ⟶ V)
    (h_a : X.presheaf.map l.op a = c) (h_b : X.presheaf.map r.op b = c)
    (l' : X.basicOpen c ⟶ X.basicOpen a) (r' : X.basicOpen c ⟶ X.basicOpen b) :
    let iU := homOfLE (X.basicOpen_le a)
    let iV := homOfLE (X.basicOpen_le b)
    let iW := homOfLE (X.basicOpen_le c)
    (∀ z : Γ(M,X.basicOpen c), ∃ (n : ℕ) (y : Γ(M,W)),
      (X.presheaf.map iW.op c) ^ n • z = M.presheaf.map iW.op y) →
    (∀ (n : ℕ) (x : Γ(M,U)), ∃ z : Γ(M,X.basicOpen a),
      (X.presheaf.map iU.op a) ^ n • z = M.presheaf.map iU.op x) →
    (∀ (n : ℕ) (x : Γ(M,V)), ∃ z : Γ(M,X.basicOpen b),
      (X.presheaf.map iV.op b) ^ n • z = M.presheaf.map iV.op x) →
    (∀ n : ℕ, Function.Injective
      (fun z : Γ(M,X.basicOpen c) => (X.presheaf.map iW.op c) ^ n • z)) →
    Function.Surjective (fun q : Γ(M,U) × Γ(M,V) =>
      M.presheaf.map l.op q.1 - M.presheaf.map r.op q.2) →
    Function.Surjective (fun q : Γ(M,X.basicOpen a) × Γ(M,X.basicOpen b) =>
      M.presheaf.map l'.op q.1 - M.presheaf.map r'.op q.2) := by
  intro iU iV iW hn hU hV hI hD q
  obtain ⟨n,y,hy⟩ := hn q
  obtain ⟨⟨u,v⟩,huv⟩ := hD y
  obtain ⟨u',hu⟩ := hU n u
  obtain ⟨v',hv⟩ := hV n v
  have ha : X.presheaf.map l'.op (X.presheaf.map iU.op a) =
      X.presheaf.map iW.op c :=
    (native_ring_restriction_square l iU l' iW a).trans
      (congrArg (fun d => X.presheaf.map iW.op d) h_a)
  have hb : X.presheaf.map r'.op (X.presheaf.map iV.op b) =
      X.presheaf.map iW.op c :=
    (native_ring_restriction_square r iV r' iW b).trans
      (congrArg (fun d => X.presheaf.map iW.op d) h_b)
  have hl : (X.presheaf.map iW.op c) ^ n • M.presheaf.map l'.op u' =
      M.presheaf.map iW.op (M.presheaf.map l.op u) := by
    calc
      _ = M.presheaf.map l'.op ((X.presheaf.map iU.op a)^n • u') := by
        rw [M.map_smul,map_pow,ha]
      _ = _ := (congrArg (fun z => M.presheaf.map l'.op z) hu).trans
        (native_section_restriction_square M l iU l' iW u)
  have hr : (X.presheaf.map iW.op c) ^ n • M.presheaf.map r'.op v' =
      M.presheaf.map iW.op (M.presheaf.map r.op v) := by
    calc
      _ = M.presheaf.map r'.op ((X.presheaf.map iV.op b)^n • v') := by
        rw [M.map_smul,map_pow,hb]
      _ = _ := (congrArg (fun z => M.presheaf.map r'.op z) hv).trans
        (native_section_restriction_square M r iV r' iW v)
  refine ⟨(u',v'),?_⟩
  apply hI n
  change (X.presheaf.map iW.op c)^n • (M.presheaf.map l'.op u' - M.presheaf.map r'.op v') =
    (X.presheaf.map iW.op c)^n • q
  rw [smul_sub,hl,hr,← map_sub]
  exact (congrArg (fun z => M.presheaf.map iW.op z) huv).trans hy.symm

end BiranII.NativePrincipalSignedDifference
