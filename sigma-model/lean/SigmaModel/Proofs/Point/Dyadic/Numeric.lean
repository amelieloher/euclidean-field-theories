module

public import SigmaModel.Proofs.Point.Square.ScaleSum
public import SigmaModel.Proofs.Spin.Grouped.Scales
public import SigmaModel.Proofs.Spin.Prediction.NormalizeTelescope

/-! The scalar stiffness summation of L7634 and L7646–L7654. -/

public section

open scoped ENNReal

namespace SigmaModel.PointDyadic

/-- A single threshold for the comparisons at all earlier scales. -/
theorem strength_bounds {n L j : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β A : ℝ} {b B : ℕ → ℝ} (hA : 0 ≤ A) (hB : 2*A+4 ≤ B j)
    (hrem : ∀ i ≤ j, IsRemaining n β ((L : ℝ)^i) (B i) ∧ |b i - B i| ≤ A) :
    B 0 = β ∧ ∀ i ≤ j, B j ≤ B i ∧ B j + stiffGamma n L * (j-i : ℕ) ≤ B i ∧
      B i ≤ B j + 2 * stiffGamma n L * (j-i : ℕ) ∧ B i/2 ≤ b i ∧ b i ≤ 2*B i ∧
      1 < b i := by
  have h0 : B 0 = β := by
    have h := (hrem 0 (Nat.zero_le _)).1
    apply isRemaining_unique hn h
    simp only [pow_zero, IsRemaining, le_refl, Real.log_one, sub_zero, true_and]
    exact ⟨h.2.1, h.2.1, trivial⟩
  refine ⟨h0, fun i hi => ?_⟩
  have hanti := SpinPredictionBounds.remaining_anti hn hL (hrem i hi).1
    (hrem j le_rfl).1 hi
  obtain ⟨hl, hu⟩ := SpinPredictionBounds.remaining_spacing hn hL (hrem i hi).1
    (hrem j le_rfl).1 hi (by linarith)
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hrem i hi).2
  exact ⟨hanti, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The normalized product of alignment factors is bounded by the stiffness ratio. -/
theorem weight_bound {n l j i : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {G : ℕ → Lattice → Lattice → ℝ} {β A : ℝ} {d : ℕ}
    {D : SpinPredictionData n l g b 0} (_hn : 3 ≤ n) (hβ : 0 < β)
    (hB₀ : B 0 = β) (hA : 0 ≤ A) (hB : 1 ≤ B j) (hlarge : 2*A ≤ B j)
    (hBi : B j ≤ B i) (hi : i ≤ j) (ht : SpinPredictionTests G B j A d D)
    (x : Lattice) :
    |D.amplitude i x / spinAmplitude n l β (B j)| ≤
      3 * (B i / B j)^spinNu n l := by
  have hpos : 0 < B i := by linarith
  have htest : |D.amplitude i x / spinAmplitude n l β (B i) - 1| ≤ A / B i := by
    simpa only [Nat.zero_add, hB₀] using (ht i (by omega) x).2.2.2.2.2.1
  have h := SpinPredictionBounds.amplitude_ratio_bound (n := n) (l := l) hβ hpos
    (by linarith : 0 < B j) hA (hlarge.trans hBi) hlarge htest
    (w := spinAmplitude n l β (B j)) (by
      have hz : 0 < spinAmplitude n l β (B j) :=
        Real.rpow_pos_of_pos (by positivity) _
      rw [div_self hz.ne', sub_self, abs_zero]
      positivity)
  rw [abs_of_nonneg (div_nonneg h.1.le h.2.1.le)]
  exact h.2.2

/-- Both the principal sum and the two accuracy sums, with constants independent of
the length of the prediction history. -/
theorem sums {n l L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (M M' : ℝ)
    (_hM : 0 < M) (hM' : max (1+spinNu n l) (1+M) < M') :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (B b : ℕ → ℝ) (j : ℕ), 1 ≤ B j →
        (∀ i ≤ j, B j + stiffGamma n L * (j-i : ℕ) ≤ B i ∧
          B i ≤ B j + 2 * stiffGamma n L * (j-i : ℕ) ∧ B i/2 ≤ b i) →
        ∀ N₁ N₂ : ℝ, 0 ≤ N₁ → 0 ≤ N₂ →
        (∑ i ∈ Finset.range j,
          (B i / B j)^spinNu n l * ((L : ℝ)^i / (B i).sqrt) *
            min N₁ ((L : ℝ)^i*N₂)) ≤
          C₁ * ((L : ℝ)^j / (B j).sqrt) * min N₁ ((L : ℝ)^j*N₂) ∧
        (∑ i ∈ Finset.range j, (B i/B j)^spinNu n l * (b i)^(-M')) +
          (∑ i ∈ Finset.range j, (B i/B j)^spinNu n l * (B i)^(-M')) ≤
          C₂ * (B j)^(-M) := by
  have hν := SpinPredictionBounds.spinNu_nonneg (l := l) hn
  have hg := SpinPredictionBounds.gamma_pos hn hL
  have hMν : spinNu n l + 1 < M' := by
    linarith [(le_max_left (1+spinNu n l) (1+M)).trans_lt hM']
  obtain ⟨C₁,hC₁,hmain⟩ := PointPredictionScaleSum.proof L hL (spinNu n l)
    (2*stiffGamma n L) hν (by positivity)
  obtain ⟨C₂,hC₂,herr⟩ := SpinErrorSum.proof (stiffGamma n L) (1/2) (spinNu n l)
    M' hg (by norm_num) hν hMν
  obtain ⟨C₃,hC₃,herr'⟩ := SpinErrorSum.proof (stiffGamma n L) 1 (spinNu n l)
    M' hg one_pos hν hMν
  refine ⟨C₁,C₂+C₃,hC₁,by positivity, ?_⟩
  intro B b j hB hs N₁ N₂ hN₁ hN₂
  have hanti (i : ℕ) (hi : i ≤ j) : B j ≤ B i := by
    have := (hs i hi).1
    linarith [mul_nonneg hg.le (Nat.cast_nonneg (α := ℝ) (j-i))]
  refine ⟨hmain j B hB (fun i hi => ⟨hanti i hi.le, (hs i hi.le).2.1⟩) N₁ N₂ hN₁ hN₂, ?_⟩
  have h1 := herr B b 0 j (Nat.zero_le _) hB (fun i hi =>
    ⟨(hs i hi).1, by linarith [(hs i hi).2.2]⟩)
  have h2 := herr' B B 0 j (Nat.zero_le _) hB (fun i hi =>
    ⟨(hs i hi).1, by simp⟩)
  rw [← Finset.range_eq_Ico] at h1 h2
  have hpow := Real.rpow_le_rpow_of_exponent_le hB
    (show 1-M' ≤ -M by linarith [(le_max_right (1+spinNu n l) (1+M)).trans_lt hM'])
  calc
    _ ≤ C₂ * B j^(1-M') + C₃ * B j^(1-M') := add_le_add h1 h2
    _ = (C₂+C₃)*B j^(1-M') := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Sum the two scalar budgets of each depth and all tensor components. -/
theorem sum_dual_budgets {I : Type} [Fintype I] {n l L : ℕ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) {M M' K : ℝ}
    (hM : 0 < M) (hM' : max (1+spinNu n l) (1+M) < M') (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B b : ℕ → ℝ) (j : ℕ), 1 ≤ B j →
        (∀ i ≤ j, B j + stiffGamma n L * (j-i : ℕ) ≤ B i ∧
          B i ≤ B j + 2 * stiffGamma n L * (j-i : ℕ) ∧ B i/2 ≤ b i) →
        ∀ N₁ N₂ s : ℝ, 0 ≤ N₁ → 0 ≤ N₂ → 0 < s →
        (∑ _ : I, ∑ i : Fin j, (ENNReal.ofReal (K*(B i/B j)^spinNu n l *
          ((L : ℝ)^(i:ℕ)/(s*(B i).sqrt)*min N₁ ((L : ℝ)^(i:ℕ)*N₂) +
            (B i)^(-M')*N₁)) +
          ENNReal.ofReal (K*(B i/B j)^spinNu n l * (b i)^(-M')*N₁))) ≤
          ENNReal.ofReal (C*((L : ℝ)^j/(s*(B j).sqrt)*min N₁ ((L : ℝ)^j*N₂) +
            (B j)^(-M)*N₁)) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hS⟩ := sums (n := n) (l := l) hn hL M M' hM hM'
  let C := ((Fintype.card I : ℝ)+1)*K*(C₁+C₂)
  refine ⟨C,by dsimp [C]; positivity, ?_⟩
  intro B b j hB hs N₁ N₂ s hN₁ hN₂ hpos
  have hBi (i : Fin j) : 0 < B i := by
    have h := (hs i i.isLt.le).1
    linarith [mul_nonneg (SpinPredictionBounds.gamma_pos hn hL).le
      (Nat.cast_nonneg (α := ℝ) (j-(i:ℕ)))]
  have hb (i : Fin j) : 0 < b i := by linarith [(hs i i.isLt.le).2.2, hBi i]
  let P (i : ℕ) := (B i/B j)^spinNu n l * ((L : ℝ)^i/(B i).sqrt) *
    min N₁ ((L : ℝ)^i*N₂)
  let E (i : ℕ) := (B i/B j)^spinNu n l * (B i)^(-M')
  let E' (i : ℕ) := (B i/B j)^spinNu n l * (b i)^(-M')
  let u (i : Fin j) := K*(B i/B j)^spinNu n l *
    ((L : ℝ)^(i:ℕ)/(s*(B i).sqrt)*min N₁ ((L : ℝ)^(i:ℕ)*N₂) + (B i)^(-M')*N₁)
  let v (i : Fin j) := K*(B i/B j)^spinNu n l * (b i)^(-M')*N₁
  have hu (i : Fin j) : 0 ≤ u i := by
    dsimp [u]
    have := hBi i
    positivity
  have hv (i : Fin j) : 0 ≤ v i := by
    dsimp [v]
    have := hBi i
    have := hb i
    positivity
  change (∑ _ : I, ∑ i : Fin j, (ENNReal.ofReal (u i) + ENNReal.ofReal (v i))) ≤ _
  simp_rw [← ENNReal.ofReal_add (hu _) (hv _)]
  have hn₀ : ∀ i : Fin j, 0 ≤ u i + v i := fun i => add_nonneg (hu i) (hv i)
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn₀ i)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun i _ => hn₀ i)]
  apply ENNReal.ofReal_le_ofReal
  have he (i : Fin j) : u i + v i = K/s * P i + K*N₁*(E i + E' i) := by
    dsimp [u,v,P,E,E']
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range P, Fin.sum_univ_eq_sum_range (fun i : ℕ => E i + E' i),
    Finset.sum_add_distrib]
  obtain ⟨hP,hE⟩ := hS B b j hB hs N₁ N₂ hN₁ hN₂
  have hP' : ∑ i ∈ Finset.range j, P i ≤
      C₁*((L : ℝ)^j/(B j).sqrt)*min N₁ ((L : ℝ)^j*N₂) := hP
  have hE' : (∑ i ∈ Finset.range j, E i) + (∑ i ∈ Finset.range j, E' i) ≤
      C₂*(B j)^(-M) := by simpa [E,E',add_comm] using hE
  calc
    _ ≤ (Fintype.card I : ℝ) *
      (K/s * (C₁*((L : ℝ)^j/(B j).sqrt)*min N₁ ((L : ℝ)^j*N₂)) +
        K*N₁*(C₂*(B j)^(-M))) := by gcongr
    _ = (Fintype.card I : ℝ)*K*(C₁*((L : ℝ)^j/(s*(B j).sqrt)*
        min N₁ ((L : ℝ)^j*N₂)) + C₂*((B j)^(-M)*N₁)) := by ring
    _ ≤ C*((L : ℝ)^j/(s*(B j).sqrt)*min N₁ ((L : ℝ)^j*N₂) + (B j)^(-M)*N₁) := by
      dsimp [C]
      have h₁ : 0 ≤ (L : ℝ)^j/(s*(B j).sqrt)*min N₁ ((L : ℝ)^j*N₂) := by positivity
      have h₂ : 0 ≤ (B j)^(-M)*N₁ := by positivity
      calc
        _ ≤ ((Fintype.card I : ℝ)+1)*K*(C₁*((L : ℝ)^j/(s*(B j).sqrt)*
            min N₁ ((L : ℝ)^j*N₂)) + C₂*((B j)^(-M)*N₁)) := by gcongr; linarith
        _ ≤ _ := by
          rw [mul_assoc (((Fintype.card I : ℝ)+1)*K) (C₁+C₂)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc
            _ ≤ (C₁+C₂)*((L : ℝ)^j/(s*(B j).sqrt)*min N₁ ((L : ℝ)^j*N₂)) +
                (C₁+C₂)*((B j)^(-M)*N₁) := by gcongr <;> linarith
            _ = _ := by ring

end SigmaModel.PointDyadic
