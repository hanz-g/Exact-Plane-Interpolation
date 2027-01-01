import EPIPaperISexticOriginalCobleDVRMarkedArc

/-! Linear algebra for the first-order original ordered marked arc.
Use the true two tangent vectors read on the actual normalization.
The remaining geometric inputs are the Hessian entries of the true
sextic and nonzero normal-frame scales, not supplied by this lemma. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev branchLeft (i : Fin 10) : K :=
  EPI.Roster.embed K (EPI.Roster.model.left (originalCobleFinTenOrder i))
private abbrev branchRight (i : Fin 10) : K :=
  EPI.Roster.embed K (EPI.Roster.model.right (originalCobleFinTenOrder i))

private theorem branchLeft_unit (i : Fin 10) : IsUnit (branchLeft K i) :=
  EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) (originalCobleFinTenOrder i)

private theorem branchRight_unit (i : Fin 10) : IsUnit (branchRight K i) :=
  EPI.Roster.model.right_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) (originalCobleFinTenOrder i)

/-- Unit-speed derivatives of the literal coordinates B/A, C/A on the
two original branches in the actual marking order. -/
abbrev originalCobleMarkedLeftTangent (i : Fin 10) (j : Fin 2) : K :=
  actualAffineImageJetCoefficient K (branchLeft K i) (branchLeft_unit K i) j
abbrev originalCobleMarkedRightTangent (i : Fin 10) (j : Fin 2) : K :=
  actualAffineImageJetCoefficient K (branchRight K i) (branchRight_unit K i) j

theorem originalCobleMarkedTangents_det_ne (i : Fin 10) :
    originalCobleMarkedLeftTangent K i 0 * originalCobleMarkedRightTangent K i 1 -
      originalCobleMarkedRightTangent K i 0 * originalCobleMarkedLeftTangent K i 1 ≠ 0 :=
  pair_tangent_det_nonzero K (originalCobleFinTenOrder i)

abbrev originalCobleTangentHessianRowValue (T : Fin 2 → K) (H : Fin 2 → Fin 2 → K)
    (w : K × K) : K :=
  T 0 * (H 0 0 * w.1 + H 0 1 * w.2) + T 1 * (H 1 0 * w.1 + H 1 1 * w.2)

/-- The two scaled linear values T·H·v on a fixed original node. These are the candidate
principal-part numerators before the geometric identification in the actual normal frame. -/
def originalCobleMarkedHessianBranchValues (i : Fin 10)
    (H : Fin 2 → Fin 2 → K) (s : K × K) (w : K × K) : K × K :=
  (s.1 * originalCobleTangentHessianRowValue K (originalCobleMarkedLeftTangent K i) H w,
    s.2 * originalCobleTangentHessianRowValue K (originalCobleMarkedRightTangent K i) H w)

omit [CharZero K] [IsAlgClosed K] in
private theorem solve_two_rows (a b c d : K) (hD : a*d-b*c ≠ 0) (p q : K) :
    ∃ x y : K, a*x+b*y=p ∧ c*x+d*y=q := by
  let D := a*d-b*c
  let x := (p*d-b*q)/D
  let y := (a*q-p*c)/D
  have e₁ : a*(p*d-b*q)+b*(a*q-p*c)=p*D := by dsimp only [D]; ring
  have e₂ : c*(p*d-b*q)+d*(a*q-p*c)=q*D := by dsimp only [D]; ring
  refine ⟨x,y,?_,?_⟩
  · dsimp only [x,y]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact (congrArg (fun z => z / D) e₁).trans (mul_div_cancel_right₀ p hD)
  · dsimp only [x,y]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact (congrArg (fun z => z / D) e₂).trans (mul_div_cancel_right₀ q hD)

theorem originalCobleMarkedHessianBranchValues_surjective
    (i : Fin 10) (H : Fin 2 → Fin 2 → K) (s : K × K)
    (hH : H 0 0 * H 1 1 - H 0 1 * H 1 0 ≠ 0)
    (hs₀ : s.1 ≠ 0) (hs₁ : s.2 ≠ 0) :
    Function.Surjective (originalCobleMarkedHessianBranchValues K i H s) := by
  let L := originalCobleMarkedLeftTangent K i
  let R := originalCobleMarkedRightTangent K i
  let a := s.1 * (L 0 * H 0 0 + L 1 * H 1 0)
  let b := s.1 * (L 0 * H 0 1 + L 1 * H 1 1)
  let c := s.2 * (R 0 * H 0 0 + R 1 * H 1 0)
  let d := s.2 * (R 0 * H 0 1 + R 1 * H 1 1)
  have he : a*d-b*c = (s.1*s.2)*(L 0*R 1-R 0*L 1)*(H 0 0*H 1 1-H 0 1*H 1 0) := by
    dsimp only [a,b,c,d]
    ring
  have hne : a*d-b*c ≠ 0 :=
    fun h => (mul_ne_zero (mul_ne_zero (mul_ne_zero hs₀ hs₁)
      (originalCobleMarkedTangents_det_ne K i)) hH) (he.symm.trans h)
  intro p
  obtain ⟨x,y,hx,hy⟩ := solve_two_rows K a b c d hne p.1 p.2
  refine ⟨(x,y),Prod.ext ?_ ?_⟩
  · change s.1 * (L 0 * (H 0 0*x+H 0 1*y)+L 1*(H 1 0*x+H 1 1*y)) = _
    exact (show _ = a*x+b*y by dsimp only [a,b]; ring).trans hx
  · change s.2 * (R 0 * (H 0 0*x+H 0 1*y)+R 1*(H 1 0*x+H 1 1*y)) = _
    exact (show _ = c*x+d*y by dsimp only [c,d]; ring).trans hy

/-- One actual ordered DVR arc simultaneously realizes the prescribed
twenty scaled tangent-Hessian values, for supplied verified Hessian
and scale data at the same nodes. -/
theorem originalCobleDVRMarkedArc_realizes_branch_Hessian_values
    (H : Fin 10 → Fin 2 → Fin 2 → K) (s ρ : Fin 10 → K × K)
    (hH : ∀ i, H i 0 0 * H i 1 1 - H i 0 1 * H i 1 0 ≠ 0)
    (hs₀ : ∀ i, (s i).1 ≠ 0) (hs₁ : ∀ i, (s i).2 ≠ 0) :
    ∃ v : Fin 10 → K × K, ∀ i,
      originalCobleMarkedHessianBranchValues K i (H i) (s i)
        (PowerSeries.coeff 1 (originalCobleDVRMarkedArc K v i).1,
          PowerSeries.coeff 1 (originalCobleDVRMarkedArc K v i).2) = ρ i := by
  classical
  have h (i : Fin 10) : ∃ w, originalCobleMarkedHessianBranchValues K i (H i) (s i) w = ρ i :=
    originalCobleMarkedHessianBranchValues_surjective K i (H i) (s i) (hH i) (hs₀ i) (hs₁ i) (ρ i)
  choose v hv using h
  refine ⟨v, fun i => ?_⟩
  exact (congrArg (originalCobleMarkedHessianBranchValues K i (H i) (s i))
    (originalCobleDVRMarkedArc_velocity K v i)).trans (hv i)

end EPIPaperISexticProj.E0AlgebraicSpecialization
