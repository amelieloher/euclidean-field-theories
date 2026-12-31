module

public import SigmaModel.Proofs.Mob.WaveScore.WeightedEnergy
public import SigmaModel.Proofs.FormCalc.Score.Closed.MobScore
public import SigmaModel.Proofs.FormCalc.Response.Graph
public import SigmaModel.Proofs.Mob.TrialDifference.Rotation
public import SigmaModel.Proofs.Screen.HoleLabel.Energy

/-! Conditional score estimate from the total and strip costs, L5593–L5596. -/

public section

namespace SigmaModel.MobWaveScore

open FormCalc MeasureTheory
open scoped InnerProductSpace

/-- The restriction of a rotation field to its intrinsic box labels. -/
theorem boxCls_rotArr {𝕜 : Type} [RCLike 𝕜] {R n : ℕ} (β : ℝ)
    (Q : Finset (Site R R)) (η : Config (Site R R) n)
    (f : Site R R → 𝕜) (A : Matrix (Fin n) (Fin n) ℝ) :
    boxCls β Q (rotArr f fun _ => A) η =
      cls (condLaw β Q η) (rotArr (fun x : Q => f x.val) fun _ => A) := by
  unfold boxCls
  congr 1
  funext q I
  simp only [boxArr, rotArr, oneArr, glue_of_mem q η (I 0).1.property]

theorem label_total {R n : ℕ} [NeZero R] (hn : 0 < n) {β h : ℝ}
    (hβ : 0 < β) (hh : 0 < h) (a : Site R R) {s : ℕ} (hs : 0 < s) (hsR : s ≤ R)
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    let Q := square a s
    let U := boxCls β Q (rotArr (fun _ => (1 : ℝ)) fun _ => A) η
    ∑ x, labelCost (fun _ => h / Real.sqrt β) U x =
      (s : ℝ)^2 * squareCost β η a s (β/h^2) A := by
  intro Q U
  have hc : Q.card = s^2 := (SquareGeometry.proof R s a hsR).1
  have hQ : Q.Nonempty := Finset.card_pos.mp (hc ▸ pow_pos hs _)
  have hp := (BoxCost.proof n R R hn β h hβ hh Q hQ η A hA).2
  rw [hp.2, ← hp.1, hc, Nat.cast_pow]
  rfl

open Classical in
theorem local_score {n R : ℕ} [NeZero R] (hn : 3 ≤ n)
    {β r B : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) (hB : 0 < B)
    {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y, |ζ x - ζ y| ≤ C * |x-y|)
    (a k : Site R R) {s : ℕ} (hs : 0 < s) (hsR : s < R)
    (η : Config (Site R R) n) {Em Eb : ℝ} (hEm : 0 ≤ Em) (_hEb : 0 ≤ Eb) :
    let Q := square a s
    let h := r * mobEpsilon B
    let t := B/β
    let z := β/r^2
    let u := r^2 * torusSymbol k
    let α := (Real.sqrt (1+u))⁻¹
    let e := mobRightDir a s η
    let A := mobTrialRotation e
    let U := boxCls β Q (rotArr (fun _ => (1 : ℝ)) fun _ => A) η
    (squareCost β η a s (β/h^2) A / t ≤ ‖Matrix.toEuclideanLin A e‖^2 + Em) →
    (∑ x ∈ Finset.univ.filter (strip r), labelCost (fun _ => h/Real.sqrt β) U x) ≤
      t*(s:ℝ)^2*Eb →
    let g := fun x => (α * mobWaveCutoff ζ a s r x : ℝ) • mobWaveProfile k s x
    let ν := condLaw β Q η
    let V := boxCls β Q (rotArr g fun _ => A) η
    ∃ S : FormSp ℂ ν 0,
      Bg.GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) V S ∧
      RCLike.re ⟪S, (minPair (extGraph ℂ ν (fun _ => h / Real.sqrt β) 0) S).fst⟫_ℂ /
        (z*t) ≤ α^2*u*‖Matrix.toEuclideanLin A e‖^2 + (Em + 2*(4*C+1)^2*Eb) := by
  classical
  intro Q h t z u α e A U htotal hstrip g ν V
  let f : Q → ℂ := fun x => g x.val
  let E := fun x => labelCost (fun _ => h/Real.sqrt β) U x
  let c := bondCount (Subtype.val : Q → Site R R)
  let w := fun x : Q => (∑ y, c x y * ‖f x-f y‖^2)/2
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast hs
  have ht : 0 < t := div_pos hB hβ
  have hz : 0 < z := div_pos hβ (sq_pos_of_pos hr0)
  have hh : 0 < h := mul_pos hr0 (Real.rpow_pos_of_pos hB _)
  have hA : A.transpose = -A := by
    ext i j
    simp [A, mobTrialRotation, Matrix.vecMulVec, mul_comm, sub_eq_add_neg, add_comm]
  have hf (x : Q) (hx : x.val ∈ screenInnerBoundary Q) : f x = 0 := by
    simp [f,g,cutoff_zero_boundary hζ hsR hr x hx]
  have he : ∀ x, 0 ≤ E x := fun x => ScreenHoleLabelEnergy.label_nonneg _ _ _
  obtain ⟨hw, hwbulk⟩ := edge_weights hζ hC hLip a k hs hsR hr
  change (∀ x, w x ≤ 2*(4*C+1)^2/((s:ℝ)*r)^2) at hw
  change (∀ x, ¬ strip r x → w x ≤ α^2*u/((s:ℝ)*r)^2) at hwbulk
  have hu : 0 ≤ u := by dsimp [u,torusSymbol]; positivity
  have hαu : α^2*u ≤ 1 := (MobLower.wave_alpha hu).2.2.2
  have hEtotal : ∑ x, E x ≤ t*(s:ℝ)^2*(‖Matrix.toEuclideanLin A e‖^2+Em) := by
    rw [show (∑ x, E x) = (s:ℝ)^2 * squareCost β η a s (β/h^2) A from
      label_total (by omega) hβ hh a hs hsR.le η A hA]
    have hp := mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp htotal) (sq_nonneg (s:ℝ))
    nlinarith only [hp]
  have hscores := FormCalc.MobScore.proof n R R (by omega) β h hβ hh Q η A hA f hf
  dsimp only at hscores
  rw [← boxCls_rotArr β Q η g A] at hscores
  let S := funCls ν fun q => rotScore β c (Bg.exteriorField Q η) f A (ambient q)
  refine ⟨S, hscores.1, ?_⟩
  have hnorm : RCLike.re ⟪S, (minPair (extGraph ℂ ν (fun _ => h/Real.sqrt β) 0) S).fst⟫_ℂ =
      ‖minPair (extGraph ℂ ν (fun _ => h/Real.sqrt β) 0) S‖^2 := by
    rw [← Response.minPair_norm]
    exact RCLike.ofReal_re _
  rw [hnorm]
  have hS := hscores.2
  rw [← boxCls_rotArr β Q η (fun _ => (1:ℝ)) A] at hS
  change ‖minPair (extGraph ℂ ν (fun _ => h/Real.sqrt β) 0) S‖^2 ≤
    β*((∑ x, ∑ y, c x y * ‖f x-f y‖^2 * ((E x+E y)/2))/2) at hS
  have hsym (x y : Q) :
      c x y * ‖f x-f y‖^2 = c y x * ‖f y-f x‖^2 := by
    dsimp [c]
    rw [Tools.bondCount_symm _ x y, norm_sub_rev]
  rw [symmetric_energy_sum _ E hsym] at hS
  change _ ≤ β*(∑ x, w x * E x) at hS
  have hwa : 0 ≤ α^2*u/((s:ℝ)*r)^2 := by positivity
  have hwb : 0 ≤ 2*(4*C+1)^2/((s:ℝ)*r)^2 := by positivity
  have hsx := weighted_energy_le w E (strip r) hwa he hw hwbulk
  have hsum := hsx.trans (add_le_add (mul_le_mul_of_nonneg_left hEtotal hwa)
    (mul_le_mul_of_nonneg_left hstrip hwb))
  apply (div_le_iff₀ (mul_pos hz ht)).mpr
  refine hS.trans ((mul_le_mul_of_nonneg_left hsum hβ.le).trans ?_)
  have hcalc : β*(α^2*u/((s:ℝ)*r)^2 * (t*(s:ℝ)^2*
      (‖Matrix.toEuclideanLin A e‖^2+Em)) +
      2*(4*C+1)^2/((s:ℝ)*r)^2*(t*(s:ℝ)^2*Eb)) =
      z*t*(α^2*u*(‖Matrix.toEuclideanLin A e‖^2+Em)+2*(4*C+1)^2*Eb) := by
    dsimp [z]
    field_simp
  rw [hcalc]
  conv_rhs => rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hz.le ht.le)
  nlinarith only [mul_le_mul_of_nonneg_right hαu hEm]

end SigmaModel.MobWaveScore
