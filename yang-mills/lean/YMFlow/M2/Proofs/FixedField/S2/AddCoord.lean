module

public import YMFlow.M2.Proofs.FixedField.S2.Charts2

/-!
# l.fixedfield, helper: coefficient bounds in additive coordinates at small `B₀`

x.critcoeff bounds the derivatives of `G` in the coordinates `exp(B)V₀` (`coarseChart`) at every small `V₀`;
x.taylorrules (c) asks for bounds of `B ↦ G(exp B)` in the additive coordinates `B₀ + B` at every small `B₀`
(`CoeffBound … B₀`). `coeffBound_add` converts: `G(exp(B₀ + B)) = chart(c(B))` with
`c(B)_l = log(exp(B₀_l + B_l)exp(-B₀_l))` linkwise (`eventually_slice_eq`); the full mixed derivative of the composite
is that of `Δchart ∘ c` (`iteratedFDeriv_Delta_comp`), whose derivatives at `0` see only the jets of the chart along
tuples of links covering the links of the slice (`Delta_basis`), so the decay `e^{-c diam}` is kept; Faà di Bruno's
bound (Mathlib `norm_iteratedFDerivWithin_comp_le`) and the scaling of the directions (`dirDeriv_smul_dirs`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology
open Filter Set

open YMFlow.Lib.SUChart (Mat lg)
open YMFlow.Lib.Taylor (contDiff_m3 eventually_M3 exists_lgk m3)

namespace YMFlow.M2.Proofs.FixedField.S2

open YMFlow

variable {N : ℕ}

theorem le_D_pow {n i : ℕ} (hi1 : 1 ≤ i) {Mk : ℝ} (hMk : 0 ≤ Mk) {s : ℕ} (hs : s ≤ n) :
    (s : ℝ) * (Mk * (n : ℝ) ^ i) ≤ ((n + 1) ^ 2 * (1 + Mk)) ^ i := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs' : (s : ℝ) ≤ n + 1 := by have : (s : ℝ) ≤ n := by exact_mod_cast hs
                                   linarith
  have h1 : (n : ℝ) ^ i ≤ (n + 1) ^ i := pow_le_pow_left₀ hn (by linarith) i
  have h2 : (1 + Mk) ≤ (1 + Mk) ^ i := le_self_pow₀ (by linarith) (by omega)
  have h3 : ((n : ℝ) + 1) ^ (i + 1) ≤ ((n : ℝ) + 1) ^ (2 * i) := pow_le_pow_right₀ (by linarith) (by omega)
  calc (s : ℝ) * (Mk * (n : ℝ) ^ i) ≤ (n + 1) * ((1 + Mk) * (n + 1) ^ i) := by
        gcongr
        · linarith
    _ = ((n : ℝ) + 1) ^ (i + 1) * (1 + Mk) := by ring
    _ ≤ ((n : ℝ) + 1) ^ (2 * i) * (1 + Mk) ^ i := by gcongr
    _ = ((n + 1) ^ 2 * (1 + Mk)) ^ i := by rw [mul_pow, pow_mul]

/-- **The bound at unit directions, for fixed data.** -/
theorem dirDeriv_add_le {G : Field ℤ (SU N) → ℝ} {m n : ℕ} {xs : Fin m → Pt ℤ} {c C : ℝ} (hc : 0 ≤ c)
    (hC : 0 ≤ C) {L : Mat N → Lie N} (hLc : ContDiff ℝ n L) (hL : ∀ᶠ M in 𝓝 (1 : Mat N), L M = lg N M)
    {δ₁ Mk : ℝ} (hδ₁ : 0 < δ₁)
    (hball : ∀ p ∈ Metric.ball (0 : Lie N × Lie N × Lie N) δ₁,
      expSU (L (m3 N p)) = expSU p.2.1 * expSU p.2.2 * expSU (-p.1))
    (hM : ∀ i ≤ n, ∀ p ∈ Metric.closedBall (0 : Lie N × Lie N × Lie N) (δ₁ / 4),
      ‖iteratedFDeriv ℝ i (fun p => L (m3 N p)) p‖ ≤ Mk)
    (B₀ : Field ℤ (Lie N)) (hB₀ : ∀ e, ‖B₀ e‖ ≤ δ₁ / 4)
    (hB : ∀ j ≤ n, CoeffBound (coarseChart G (expField B₀)) 0 xs j c C)
    (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) (hY : ∀ i, ‖Ys i‖ ≤ 1) :
    |dirDeriv (fun B => G (expField B)) B₀ fs Ys| ≤
      (n.factorial * (C * (((n * Fintype.card (LieIdx N) : ℕ) : ℝ) + 1) ^ n) *
        ((n + 1) ^ 2 * (1 + Mk)) ^ n) * Real.exp (-(c * ptDiam (Fin.append xs fun i => (fs i).1))) := by
  have hMk : 0 ≤ Mk := (norm_nonneg _).trans (hM 0 (Nat.zero_le n) 0
    (Metric.mem_closedBall_self (by positivity)))
  set S := Finset.univ.image fs with hSd
  set g := chart G S (expField B₀) with hgd
  set cc := cmap L S B₀ fs Ys with hccd
  have hg : ContDiffAt ℝ n g 0 := contDiffAt_chart (hB n le_rfl).1 S
  have hcc : ContDiff ℝ n cc := contDiff_cmap hLc S B₀ fs Ys
  have hcc0 : cc 0 = 0 := cmap_zero hL S B₀ fs Ys
  have hes : ∀ i, fs i ∈ S := fun i => Finset.mem_image_of_mem fs (Finset.mem_univ i)
  have heq := eventually_slice_eq hball G S B₀ (fun l _ => by linarith [hB₀ l]) fs Ys hes
  have h1 : dirDeriv (fun B => G (expField B)) B₀ fs Ys =
      iteratedFDeriv ℝ n (fun t => g (cc t)) 0 (fun i => Pi.single i 1) := by
    unfold dirDeriv
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ heq n).self_of_nhds]
  have hS : ∀ l : S, ∃ i, fs i = l.1 := fun l => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 l.2
    exact ⟨i, hi⟩
  have h2 := iteratedFDeriv_Delta_comp hg hcc hcc0 fs hS fun i t l hl => cmap_killL fs Ys i t l hl
  rw [h1, ← h2]
  -- the bound by Faà di Bruno
  obtain ⟨u, hu, huc⟩ := (contDiffAt_Delta hg).contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨t₀, ht₀u, ht₀o, h0t₀⟩ := mem_nhds_iff.1 hu
  have hΔ : ContDiffOn ℝ n (Delta S g) t₀ := huc.mono ht₀u
  set s := cc ⁻¹' t₀ with hsd
  have hs : IsOpen s := ht₀o.preimage hcc.continuous
  have h0s : (0 : Fin n → ℝ) ∈ s := by show cc 0 ∈ t₀; rw [hcc0]; exact h0t₀
  set d := Fintype.card (LieIdx N)
  set K := C * Real.exp (-(c * ptDiam (Fin.append xs fun i => (fs i).1))) with hKd
  have hK : 0 ≤ K := by positivity
  have hcardS : S.card ≤ n := Finset.card_image_le.trans (by simp)
  have hCb : ∀ j, j ≤ n → ‖iteratedFDerivWithin ℝ j (Delta S g) t₀ (cc 0)‖ ≤
      K * (((n * d : ℕ) : ℝ) + 1) ^ n := by
    intro j hj
    rw [hcc0, iteratedFDerivWithin_of_isOpen j ht₀o h0t₀]
    have hgj : ContDiffAt ℝ j g 0 := hg.of_le (by exact_mod_cast hj)
    refine (norm_le_of_basis _ hK fun l α => ?_).trans ?_
    · rw [Delta_basis hgj]
      split_ifs with hcov
      · rw [iteratedFDeriv_chart_basis hgj]
        have hb := (hB j hj).2 (fun i => (l i).1) (fun i => lieBasis N (α i))
        have hu1 : ∏ i, ‖lieBasis N (α i)‖ = 1 :=
          Finset.prod_eq_one fun i _ => (lieBasis N).orthonormal.1 (α i)
        rw [hu1, mul_one] at hb
        refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
        have hmono : ptDiam (Fin.append xs fun i => (fs i).1) ≤
            ptDiam (Fin.append xs fun i => ((fun i => (l i).1) i).1) :=
          ptDiam_append_mono xs _ _ fun i => by
            obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hcov (hes i))
            exact ⟨k, by simp only; rw [hk]⟩
        have hmono' : (ptDiam (Fin.append xs fun i => (fs i).1) : ℝ) ≤
            ptDiam (Fin.append xs fun i => ((fun i => (l i).1) i).1) := by exact_mod_cast hmono
        exact neg_le_neg (mul_le_mul_of_nonneg_left hmono' hc)
      · rw [abs_zero]; exact hK
    · refine mul_le_mul_of_nonneg_left ?_ hK
      have hb1 : ((Fintype.card S * d : ℕ) : ℝ) ≤ ((n * d : ℕ) : ℝ) + 1 := by
        have : Fintype.card S * d ≤ n * d := Nat.mul_le_mul_right d (by rw [Fintype.card_coe]; exact hcardS)
        have : ((Fintype.card S * d : ℕ) : ℝ) ≤ ((n * d : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      calc ((Fintype.card S * d : ℕ) : ℝ) ^ j ≤ (((n * d : ℕ) : ℝ) + 1) ^ j :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hb1 j
        _ ≤ (((n * d : ℕ) : ℝ) + 1) ^ n := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (n * d)]) hj
  have hDb : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i cc s 0‖ ≤ ((n + 1) ^ 2 * (1 + Mk)) ^ i := by
    intro i hi1 hin
    rw [iteratedFDerivWithin_of_isOpen i hs h0s]
    have := norm_iteratedFDeriv_cmap_le hLc (S := S) (B₀ := B₀) fs Ys hY (ρ := δ₁ / 4) (fun l _ => hB₀ l) hin (hM i hin)
    exact this.trans (le_D_pow hi1 hMk hcardS)
  have hmain := norm_iteratedFDerivWithin_comp_le hΔ hcc.contDiffOn le_rfl ht₀o.uniqueDiffOn hs.uniqueDiffOn
    (fun t ht => ht) h0s hCb hDb
  rw [iteratedFDerivWithin_of_isOpen n hs h0s] at hmain
  have hle := (iteratedFDeriv ℝ n (Delta S g ∘ cc) 0).le_opNorm (fun i => (Pi.single i 1 : Fin n → ℝ))
  have hprod : ∏ i : Fin n, ‖(Pi.single i 1 : Fin n → ℝ)‖ = 1 :=
    Finset.prod_eq_one fun i _ => by rw [Pi.norm_single, norm_one]
  rw [hprod, mul_one] at hle
  rw [← Real.norm_eq_abs]
  refine (hle.trans hmain).trans (le_of_eq ?_)
  rw [hKd]; ring

/-- **Coefficient bounds in additive coordinates at small `B₀`**, with `δ` and `C'` depending only on
`n`, `c`, `C`, `δ₀`. -/
theorem coeffBound_add (n : ℕ) {c C δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hc : 0 ≤ c) (hC0 : 0 ≤ C) :
    ∃ δ C' : ℝ, 0 < δ ∧ ∀ (G : Field ℤ (SU N) → ℝ) (m : ℕ) (xs : Fin m → Pt ℤ),
      (∀ B₀ : Field ℤ (Lie N), (∀ e, ‖B₀ e‖ ≤ δ₀) → ∀ j ≤ n,
        CoeffBound (coarseChart G (expField B₀)) 0 xs j c C) →
      ∀ B₀ : Field ℤ (Lie N), (∀ e, ‖B₀ e‖ ≤ δ) →
        CoeffBound (fun B => G (expField B)) B₀ xs n c C' := by
  obtain ⟨L, hLc, hL⟩ := exists_lgk (N := N) n
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_M3 hL)
  have hM3 : ContDiff ℝ n (fun p => L (m3 N p)) := hLc.comp contDiff_m3
  have hK : ∀ i, ∃ Mi : ℝ, i ≤ n → ∀ p ∈ Metric.closedBall (0 : Lie N × Lie N × Lie N) (δ₁ / 4),
      ‖iteratedFDeriv ℝ i (fun p => L (m3 N p)) p‖ ≤ Mi := fun i => by
    by_cases hi : i ≤ n
    · obtain ⟨Mi, hMi⟩ := (isCompact_closedBall (0 : Lie N × Lie N × Lie N) (δ₁ / 4)).exists_bound_of_continuousOn
        (hM3.continuous_iteratedFDeriv (by exact_mod_cast hi)).continuousOn
      exact ⟨Mi, fun _ p hp => hMi p hp⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Mf hMf using hK
  set Mk : ℝ := ∑ i ∈ Finset.range (n + 1), |Mf i| with hMk
  have hMfk : ∀ i ≤ n, Mf i ≤ Mk := fun i hi =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |Mf i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have hMb : ∀ i ≤ n, ∀ p ∈ Metric.closedBall (0 : Lie N × Lie N × Lie N) (δ₁ / 4),
      ‖iteratedFDeriv ℝ i (fun p => L (m3 N p)) p‖ ≤ Mk := fun i hi p hp =>
    (hMf i hi p hp).trans (hMfk i hi)
  refine ⟨min δ₀ (δ₁ / 4), (n.factorial * (C * (((n * Fintype.card (LieIdx N) : ℕ) : ℝ) + 1) ^ n) *
      ((n + 1) ^ 2 * (1 + Mk)) ^ n), lt_min hδ₀ (by positivity), fun G m xs hG B₀ hB₀ => ?_⟩
  have hB₀₁ : ∀ e, ‖B₀ e‖ ≤ δ₁ / 4 := fun e => (hB₀ e).trans (min_le_right _ _)
  have hB := hG B₀ (fun e => (hB₀ e).trans (min_le_left _ _))
  have hsl : SmoothSlicesAt n (fun B => G (expField B)) B₀ := by
    intro k es Xs
    set S := Finset.univ.image es
    have hg := contDiffAt_chart (hB n le_rfl).1 S
    have hes : ∀ i, es i ∈ S := fun i => Finset.mem_image_of_mem es (Finset.mem_univ i)
    have heq := eventually_slice_eq hball G S B₀ (fun l _ => by linarith [hB₀₁ l]) es Xs hes
    have hg' : ContDiffAt ℝ n (chart G S (expField B₀)) (cmap L S B₀ es Xs 0) := by
      rw [cmap_zero hL]; exact hg
    exact (hg'.comp 0 (contDiff_cmap hLc S B₀ es Xs).contDiffAt).congr_of_eventuallyEq heq
  refine ⟨hsl, fun fs Ys => ?_⟩
  have hYs : (fun i => ‖Ys i‖ • (‖Ys i‖⁻¹ • Ys i)) = Ys := by
    funext i
    by_cases h : Ys i = 0
    · simp [h]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.2 h) (Ys i)
  have key := dirDeriv_smul_dirs (fun B => G (expField B)) B₀ fs (fun i => ‖Ys i‖⁻¹ • Ys i)
    (fun i => ‖Ys i‖) (hsl n fs _)
  rw [hYs] at key
  have hY1 : ∀ i, ‖‖Ys i‖⁻¹ • Ys i‖ ≤ 1 := fun i => by
    rw [norm_smul, norm_inv, norm_norm]
    by_cases h : Ys i = 0
    · simp [h]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have hb := dirDeriv_add_le hc hC0 hLc hL hδ₁ hball hMb B₀ hB₀₁ hB fs _ hY1
  rw [key, abs_mul, Finset.abs_prod]
  simp only [abs_norm]
  have hP : 0 ≤ ∏ i, ‖Ys i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  calc (∏ i, ‖Ys i‖) * |dirDeriv (fun B => G (expField B)) B₀ fs fun i => ‖Ys i‖⁻¹ • Ys i| ≤
      (∏ i, ‖Ys i‖) * ((n.factorial * (C * (((n * Fintype.card (LieIdx N) : ℕ) : ℝ) + 1) ^ n) *
        ((n + 1) ^ 2 * (1 + Mk)) ^ n) * Real.exp (-(c * ptDiam (Fin.append xs fun i => (fs i).1)))) :=
        mul_le_mul_of_nonneg_left hb hP
    _ = _ := by ring

end YMFlow.M2.Proofs.FixedField.S2
