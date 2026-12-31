module

public import SigmaModel.Proofs.Mob.WaveScore.Geometry
public import SigmaModel.Proofs.Mob.UpperProfile.WaveAlgebra

/-! Site weights of the scaled wave (MobWaveScore, L5593–L5596). -/

public section

namespace SigmaModel.MobWaveScore

open FormCalc MobUpperProfile MobLower

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
private theorem sum_indicator {Q : Finset (Site R R)} (z : Site R R) (M : ℝ)
    (hM : 0 ≤ M) :
    (∑ y : Q, if y.val = z then M else 0) ≤ M := by
  classical
  by_cases hz : z ∈ Q
  · let y₀ : Q := ⟨z,hz⟩
    have he (y : Q) : y.val = z ↔ y = y₀ :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [he]
  · have he (y : Q) : y.val ≠ z := fun h => hz (h ▸ y.property)
    simp [he, hM]

omit [NeZero R] in
private theorem edge_sum {Q : Finset (Site R R)} (f : Q → ℂ) (x : Q)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hf : ∀ (y : Q) (i : Fin 2),
      (y.val = x.val + step R R i ∨ y.val = x.val - step R R i) →
      ‖f x - f y‖ ^ 2 ≤ M i) :
    (∑ y, bondCount (Subtype.val : Q → Site R R) x y * ‖f x - f y‖ ^ 2) / 2 ≤
      ∑ i, M i := by
  classical
  unfold bondCount
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (i : Fin 2) :
      (∑ y : Q, ((if y.val = x.val + step R R i then (1 : ℝ) else 0) +
        (if x.val = y.val + step R R i then 1 else 0)) * ‖f x - f y‖ ^ 2) ≤
        2 * M i := by
    simp only [add_mul, Finset.sum_add_distrib]
    have he (y : Q) : x.val = y.val + step R R i ↔
        y.val = x.val - step R R i := (sub_eq_iff_eq_add.symm).trans eq_comm
    simp only [he]
    have hp (z : Site R R)
        (hz : ∀ y : Q, y.val = z → ‖f x - f y‖ ^ 2 ≤ M i) :
        (∑ y : Q, (if y.val = z then (1 : ℝ) else 0) * ‖f x - f y‖ ^ 2) ≤ M i := by
      refine le_trans (Finset.sum_le_sum (g := fun y => if y.val = z then M i else 0) ?_)
        (sum_indicator z _ (hM i))
      intro y _
      split
      · simpa only [one_mul] using hz y (by assumption)
      · simp
    linarith [hp _ (fun y hy => hf y i (Or.inl hy)),
      hp _ (fun y hy => hf y i (Or.inr hy))]
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  rw [← Finset.mul_sum] at hh
  linarith

private theorem phase_edge (k x : Site R R) (s : ℕ) (α : ℝ) (hα : 0 ≤ α)
    (d : Site R R) :
    ‖α • mobWaveProfile k s (x+d) - α • mobWaveProfile k s x‖ =
      α * (s : ℝ)⁻¹ * ‖wavePhase k d - 1‖ := by
  change ‖α • ((s : ℂ)⁻¹ * wavePhase k (x+d)) -
    α • ((s : ℂ)⁻¹ * wavePhase k x)‖ = _
  rw [wavePhase_add]
  rw [show α • ((s : ℂ)⁻¹ * (wavePhase k x * wavePhase k d)) -
      α • ((s : ℂ)⁻¹ * wavePhase k x) =
      α • ((s : ℂ)⁻¹ * wavePhase k x * (wavePhase k d - 1)) by
    simp only [Complex.real_smul]; ring]
  rw [norm_smul, Real.norm_of_nonneg hα, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
    wavePhase_norm, mul_one]
  ring

/-- The two site weight bounds used in L5593. -/
theorem edge_weights {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    {C : ℝ} (hC : 0 ≤ C) (hLip : ∀ x y, |ζ x - ζ y| ≤ C * |x-y|)
    (a k : Site R R) {s : ℕ} (hs : 0 < s) (hsR : s < R) {r : ℝ} (hr : 1 ≤ r) :
    let Q := square a s
    let α := (Real.sqrt (1 + r^2 * torusSymbol k))⁻¹
    let f : Q → ℂ := fun x =>
      (α * mobWaveCutoff ζ a s r x.val : ℝ) • mobWaveProfile k s x.val
    let w := fun x : Q =>
      (∑ y, bondCount (Subtype.val : Q → Site R R) x y * ‖f x - f y‖^2)/2
    (∀ x, w x ≤ 2*(4*C+1)^2/((s : ℝ)*r)^2) ∧
    ∀ x, ¬ strip r x → w x ≤ α^2 * (r^2 * torusSymbol k)/((s : ℝ)*r)^2 := by
  dsimp only
  let Q := square a s
  let α := (Real.sqrt (1 + r^2 * torusSymbol k))⁻¹
  let g := fun x => (α * mobWaveCutoff ζ a s r x : ℝ) • mobWaveProfile k s x
  let f : Q → ℂ := fun x => g x.val
  let w := fun x : Q =>
    (∑ y, bondCount (Subtype.val : Q → Site R R) x y * ‖f x - f y‖^2)/2
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
  have ha : 0 ≤ α := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hprof : MobProfileBound Q r (4*C+1) s g :=
    (trial_profiles hζ hC hLip a k hs hsR hr).1
  change (∀ x, w x ≤ _) ∧ ∀ x, ¬ strip r x → w x ≤ _
  constructor
  · intro x
    have hp (z : Q) (i : Fin 2) (hy : z.val + step R R i ∈ Q) :
        ‖g (z.val + step R R i) - g z.val‖ ≤ (4*C+1)/((s:ℝ)*r) :=
      (le_div_iff₀ (mul_pos hs0 hr0)).mpr (by
        rw [mul_comm]; exact hprof.2 z.val z.property i hy)
    refine (edge_sum f x (fun _ => ((4*C+1)/((s:ℝ)*r))^2)
      (fun _ => sq_nonneg _) ?_).trans_eq ?_
    · intro y i hy
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rcases hy with hy | hy
      · rw [norm_sub_rev, show f y = g y.val by rfl, hy]
        exact hp x i (hy ▸ y.property)
      · have he : y.val + step R R i = x.val := by rw [hy]; abel
        simpa only [f, ← he] using hp y i (he.symm ▸ x.property)
    · rw [Fin.sum_univ_two, div_pow]
      ring
  · intro x hx
    obtain ⟨hχ, hχn⟩ := cutoff_bulk hζ hsR hr x hx
    have hf (y : Q) (hy : mobWaveCutoff ζ a s r y.val = 1) :
        f y = α • mobWaveProfile k s y.val := by simp [f,g,hy]
    let M := fun i : Fin 2 => (α * (s:ℝ)⁻¹ * ‖wavePhase k (step R R i)-1‖)^2
    refine (edge_sum f x M (fun _ => sq_nonneg _) ?_).trans_eq ?_
    · intro y i hy
      rw [hf x hχ, hf y (hχn y i hy), norm_sub_rev]
      rcases hy with hy | hy
      · rw [hy, phase_edge k _ s α ha]
      · rw [hy, show x.val - step R R i = x.val + -(step R R i) by abel,
          phase_edge k _ s α ha, wavePhase_difference_neg]
    · change (∑ i, M i) = α^2 * (r^2 * torusSymbol k)/((s : ℝ)*r)^2
      simp only [M, mul_pow, ← Finset.mul_sum, wavePhase_symbol]
      field_simp

end SigmaModel.MobWaveScore
