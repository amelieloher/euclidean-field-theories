module

public import YMFlow.M2.Proofs.FixedField.S4.WSum

/-!
# l.fixedfield, helper: `𝒦_n = (n!)⁻¹ Σ_fs Λ(J_∞)(fs, A∘fs)`

`[tⁿ]𝒦 = Σ_p (n!)⁻¹ Σ_fs Λ(D_p)` (`taylor_tsum`, `taylor_term_tsum`). The double sum is absolutely convergent:
`|Λ(D_p)(fs)| ≤ Q (1 + d_p)^{n+2} ‖a_{X_p}‖_{C^{n+2}}`, zero unless `g` and all `fs i` lie in `X_p + x_p`, and there are
at most `(64(1+d_p)^4)^n` such `fs` (`abs_lam_le`, `abs_T_le`, `summable_T`); so the sums are exchanged, and
`Σ_p D_p = coverForm W_0 = G_{0,·}` (`lam_tsum`, `actionForms_zero_apply`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.Graphs (card_le_ball_CriticalField)
open YMFlow.Lib.Series (coverForm_apply' fT summable_derivForm)
open YMFlow.Lib.Taylor (norm_derivX_le summable_wq wq wq_nonneg)
open YMFlow.Lib.Torus (mem_shiftLinks norm_derivForm_le norm_derivX_shift)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The sizes of the derivatives of `bch` at `0` up to the order `m`. -/
def kb (N m : ℕ) : ℝ := ∑ k ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ k (S1.bchL N) 0‖

theorem kb_nonneg (N m : ℕ) : 0 ≤ kb N m := Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- **The bound of `Λ`.** -/
theorem abs_lam_le {m : ℕ} (J : (k : ℕ) → (Fin k → Link ℤ) → (Fin k → Lie N) → ℝ) (L₀ : Finset (Link ℤ))
    (dirs : Fin m → Field ℤ (Lie N) × Field ℤ (Lie N)) {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hJ : ∀ k ≤ m, ∀ ls Zs, |J k ls Zs| ≤ M * ∏ i, ‖Zs i‖)
    (hd : ∀ i l, ‖(dirs i).1 l‖ ≤ R ∧ ‖(dirs i).2 l‖ ≤ R) :
    |Lam J L₀ dirs| ≤ (Fintype.card (OrderedFinpartition m) : ℝ) *
      ((1 + (L₀.card : ℝ)) ^ m * (M * ((1 + kb N m) ^ m * R ^ m))) := by
  have hKb := kb_nonneg N m
  set B := M * ((1 + kb N m) ^ m * R ^ m) with hBdef
  have hB : 0 ≤ B := by positivity
  have hterm : ∀ (c : OrderedFinpartition m) (ls : Fin c.length → L₀),
      |J c.length (fun j => (ls j : Link ℤ)) (fun j => wv dirs c j (ls j))| ≤ B := by
    intro c ls
    refine (hJ _ c.length_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hM)
    have hw : ∀ j, ‖wv dirs c j (ls j)‖ ≤ (1 + kb N m) * ∏ _r : Fin (c.partSize j), R := by
      intro j
      unfold wv
      refine ((iteratedFDeriv ℝ _ (S1.bchL N) 0).le_opNorm _).trans ?_
      refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      · have h1 := Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k (S1.bchL N) 0‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le (c.partSize_le j)))
        have h2 : ∑ k ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ k (S1.bchL N) 0‖ = kb N m := rfl
        linarith
      · exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ =>
          norm_prod_le_iff.2 ⟨(hd _ _).1, (hd _ _).2⟩
    refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => hw j).trans ?_
    have hp := c.prod_sigma_eq_prod (fun _ : Fin m => R)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hp, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) c.length_le) (pow_nonneg hR _)
  unfold Lam
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hin : ∀ c : OrderedFinpartition m,
      |∑ ls : Fin c.length → L₀, J c.length (fun j => (ls j : Link ℤ)) (fun j => wv dirs c j (ls j))| ≤
        (1 + (L₀.card : ℝ)) ^ m * B := by
    intro c
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ls _ => hterm c ls).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ hB
    push_cast
    have h0 : (0 : ℝ) ≤ L₀.card := Nat.cast_nonneg _
    exact (pow_le_pow_left₀ h0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) c.length_le)
  refine (Finset.sum_le_sum fun c _ => hin c).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem abs_derivForm_fT_le (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) {k m : ℕ} (hk : k ≤ m)
    (ls : Fin k → Link ℤ) (Zs : Fin k → Lie N) :
    |derivForm (fT W p) (shiftLinks p.1 p.2) k ls Zs| ≤ (cNorm (W.a p.2) p.2 m).toReal * ∏ i, ‖Zs i‖ := by
  rw [← Real.norm_eq_abs]
  refine ((derivForm (fT W p) (shiftLinks p.1 p.2) k ls).le_opNorm Zs).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  refine (norm_derivForm_le _ _ _ _).trans ?_
  unfold fT
  rw [norm_derivX_shift]
  exact norm_derivX_le W p.2 _ hk

theorem norm_atLink_le (f l : Link ℤ) (Y : Lie N) : ‖atLink f Y l‖ ≤ ‖Y‖ := by
  simp only [atLink, Pi.single_apply]
  split_ifs <;> simp

theorem tdirsZ_le {n : ℕ} (g g' : Link ℤ) (u u' : Lie N) (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) {R : ℝ}
    (hR : 0 ≤ R) (hu : ‖u‖ ≤ R) (hu' : ‖u'‖ ≤ R) (hY : ∀ i, ‖Ys i‖ ≤ R) :
    ∀ k l, ‖(tdirsZ g g' u u' fs Ys k).1 l‖ ≤ R ∧ ‖(tdirsZ g g' u u' fs Ys k).2 l‖ ≤ R := by
  intro k l
  have h0 : ‖(0 : Field ℤ (Lie N)) l‖ ≤ R := by rw [Pi.zero_apply, norm_zero]; exact hR
  refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun i => ?_) k) k
  · simp only [tdirsZ, Fin.snoc_last]
    exact ⟨(norm_atLink_le _ _ _).trans hu', h0⟩
  · simp only [tdirsZ, Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨(norm_atLink_le _ _ _).trans hu, h0⟩
  · simp only [tdirsZ, Fin.snoc_castSucc]
    exact ⟨h0, (norm_atLink_le _ _ _).trans (hY i)⟩

/-- **`Λ` vanishes when `g` sits outside `S`.** -/
theorem lam_vanish_g {n : ℕ} {F : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)} (g g' : Link ℤ) (u u' : Lie N)
    (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) (hg : g ∉ S) :
    Lam (fun k ls Zs => derivForm F S k ls Zs) (L0Z g g' fs) (tdirsZ g g' u u' fs Ys) = 0 := by
  unfold Lam
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun ls _ => ?_
  by_cases hl : (ls (c.index (Fin.castSucc (Fin.last n))) : Link ℤ) = g
  · have h : ¬ ∀ j, (ls j : Link ℤ) ∈ S := fun h => hg (hl ▸ h _)
    simp only [derivForm, dif_neg h]
    rfl
  · have hw : wv (tdirsZ g g' u u' fs Ys) c (c.index (Fin.castSucc (Fin.last n)))
        (ls (c.index (Fin.castSucc (Fin.last n)))) = 0 := by
      unfold wv
      refine ContinuousMultilinearMap.map_coord_zero _ (c.invEmbedding (Fin.castSucc (Fin.last n))) ?_
      rw [c.emb_invEmbedding]
      simp [tdirsZ, atLink, hl]
    exact ContinuousMultilinearMap.map_coord_zero _ _ hw

theorem card_L0Z_le {n : ℕ} (g g' : Link ℤ) (fs : Fin n → Link ℤ) : ((L0Z g g' fs).card : ℝ) ≤ n + 2 := by
  have h1 : (L0Z g g' fs).card ≤ n + 2 := by
    unfold L0Z
    refine (Finset.card_insert_le _ _).trans ?_
    have h2 := Finset.card_insert_le g' (Finset.univ.image fs)
    have h3 : (Finset.univ.image fs).card ≤ n := (Finset.card_image_le).trans (by simp)
    omega
  exact_mod_cast h1

/-- The terms of the double sum. -/
def Tpf (W : LocalTerms N c Cj) (g g' : Link ℤ) (u u' : Lie N) (A : Field ℤ (Lie N)) {n : ℕ}
    (p : Pt ℤ × Finset (Link ℤ)) (fs : Fin n → Link ℤ) : ℝ :=
  Lam (fun k ls Zs => derivForm (fT W p) (shiftLinks p.1 p.2) k ls Zs) (L0Z g g' fs)
    (tdirsZ g g' u u' fs fun i => A (fs i))

/-- The constant of the bound of `Tpf`. -/
def qT (N n : ℕ) (g : Link ℤ) (u u' : Lie N) : ℝ :=
  (Fintype.card (OrderedFinpartition (n + 2)) : ℝ) * ((n + 3 : ℝ) ^ (n + 2) *
    ((1 + kb N (n + 2)) ^ (n + 2) * (‖u‖ + ‖u'‖ + 1 + (pdist g.1 0 : ℝ)) ^ (n + 2)))

theorem qT_nonneg (N n : ℕ) (g : Link ℤ) (u u' : Lie N) : 0 ≤ qT N n g u u' := by
  unfold qT
  have := kb_nonneg N (n + 2)
  have : (0 : ℝ) ≤ pdist g.1 0 := Nat.cast_nonneg _
  positivity

/-- The dominating function. -/
def bT (W : LocalTerms N c Cj) (g : Link ℤ) (u u' : Lie N) (n : ℕ)
    (x : (Pt ℤ × Finset (Link ℤ)) × (Fin n → Link ℤ)) : ℝ :=
  if g ∈ shiftLinks x.1.1 x.1.2 ∧ x.2 ∈ Fintype.piFinset (fun _ : Fin n => shiftLinks x.1.1 x.1.2) then
    qT N n g u u' * ((1 + (dOrigin x.1.2 : ℝ)) ^ (n + 2) * (cNorm (W.a x.1.2) x.1.2 (n + 2)).toReal)
  else 0

theorem bT_nonneg (W : LocalTerms N c Cj) (g : Link ℤ) (u u' : Lie N) (n : ℕ) : 0 ≤ bT W g u u' n := by
  intro x
  unfold bT
  have := qT_nonneg N n g u u'
  split_ifs
  · exact mul_nonneg this (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  · exact le_rfl

theorem abs_T_le (W : LocalTerms N c Cj) (X : Lie N) (hX : ‖X‖ = 1) (g g' : Link ℤ) (u u' : Lie N) (n : ℕ)
    (x : (Pt ℤ × Finset (Link ℤ)) × (Fin n → Link ℤ)) :
    |Tpf W g g' u u' (magA1 X) x.1 x.2| ≤ bT W g u u' n x := by
  obtain ⟨p, fs⟩ := x
  show |Tpf W g g' u u' (magA1 X) p fs| ≤ _
  unfold bT
  split_ifs with h
  · obtain ⟨hg, hfs⟩ := h
    rw [Fintype.mem_piFinset] at hfs
    rw [mem_shiftLinks] at hg
    set P : ℝ := (pdist g.1 0 : ℝ)
    set d : ℝ := (dOrigin p.2 : ℝ)
    have hP : 0 ≤ P := Nat.cast_nonneg _
    have hd : 0 ≤ d := Nat.cast_nonneg _
    set R : ℝ := ‖u‖ + ‖u'‖ + (1 + P) * (1 + d) with hRdef
    have hR : 0 ≤ R := by positivity
    have hPd : 0 ≤ (1 + P) * (1 + d) := by positivity
    have hu1 : ‖u‖ ≤ R := by linarith [norm_nonneg u']
    have hu2 : ‖u'‖ ≤ R := by linarith [norm_nonneg u]
    have hY : ∀ i, ‖magA1 X (fs i)‖ ≤ R := by
      intro i
      have hi := (mem_shiftLinks _ _ _).1 (hfs i)
      refine (norm_magA1_le X hX _).trans ((pdist_le_of_shift hg hi).trans ?_)
      have := norm_nonneg u
      have := norm_nonneg u'
      linarith
    have hL := abs_lam_le (N := N) (fun k ls Zs => derivForm (fT W p) (shiftLinks p.1 p.2) k ls Zs)
      (L0Z g g' fs) (tdirsZ g g' u u' fs fun i => magA1 X (fs i)) ENNReal.toReal_nonneg hR
      (fun k hk ls Zs => abs_derivForm_fT_le W p hk ls Zs)
      (tdirsZ_le g g' u u' fs _ hR hu1 hu2 hY)
    unfold Tpf
    refine hL.trans ?_
    have hc := card_L0Z_le g g' fs
    have hRle : R ≤ (‖u‖ + ‖u'‖ + 1 + P) * (1 + d) := by
      have := norm_nonneg u
      have := norm_nonneg u'
      nlinarith
    have hRm : R ^ (n + 2) ≤ (‖u‖ + ‖u'‖ + 1 + P) ^ (n + 2) * (1 + d) ^ (n + 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hR hRle _
    have hcm : (1 + ((L0Z g g' fs).card : ℝ)) ^ (n + 2) ≤ (n + 3 : ℝ) ^ (n + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hcn : 0 ≤ (cNorm (W.a p.2) p.2 (n + 2)).toReal := ENNReal.toReal_nonneg
    have hKb := kb_nonneg N (n + 2)
    have hO : (0 : ℝ) ≤ Fintype.card (OrderedFinpartition (n + 2)) := Nat.cast_nonneg _
    unfold qT
    calc (Fintype.card (OrderedFinpartition (n + 2)) : ℝ) * ((1 + ((L0Z g g' fs).card : ℝ)) ^ (n + 2) *
          ((cNorm (W.a p.2) p.2 (n + 2)).toReal * ((1 + kb N (n + 2)) ^ (n + 2) * R ^ (n + 2))))
        ≤ (Fintype.card (OrderedFinpartition (n + 2)) : ℝ) * ((n + 3 : ℝ) ^ (n + 2) *
          ((cNorm (W.a p.2) p.2 (n + 2)).toReal * ((1 + kb N (n + 2)) ^ (n + 2) *
            ((‖u‖ + ‖u'‖ + 1 + P) ^ (n + 2) * (1 + d) ^ (n + 2))))) := by gcongr
      _ = _ := by ring
  · have h' : ¬ (g ∈ shiftLinks p.1 p.2 ∧ fs ∈ Fintype.piFinset fun _ : Fin n => shiftLinks p.1 p.2) := h
    rw [not_and_or] at h'
    rcases h' with hg | hfs
    · rw [Tpf, lam_vanish_g g g' u u' fs _ hg, abs_zero]
    · rw [Fintype.mem_piFinset] at hfs
      push Not at hfs
      obtain ⟨i, hi⟩ := hfs
      rw [Tpf, lam_vanish g g' u u' fs _ hi, abs_zero]

theorem summable_bT (W : LocalTerms N c Cj) (g : Link ℤ) (u u' : Lie N) (n : ℕ) :
    Summable (bT W g u u' n) := by
  refine (summable_prod_of_nonneg (bT_nonneg W g u u' n)).2 ⟨fun p => ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := Fintype.piFinset fun _ : Fin n => shiftLinks p.1 p.2) fun fs hfs => ?_
    simp only [bT, hfs, and_false, if_false]
  · have hq := qT_nonneg N n g u u'
    refine Summable.of_nonneg_of_le (fun p => tsum_nonneg fun fs => bT_nonneg W g u u' n (p, fs)) (fun p => ?_)
      ((summable_wq W (n + 2) (n + 2 + 4 * n) g).mul_left (64 ^ n * qT N n g u u'))
    rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin n => shiftLinks p.1 p.2) fun fs hfs => by
      simp only [bT, hfs, and_false, if_false]]
    have hd : (0 : ℝ) ≤ dOrigin p.2 := Nat.cast_nonneg _
    have hcn : 0 ≤ (cNorm (W.a p.2) p.2 (n + 2)).toReal := ENNReal.toReal_nonneg
    by_cases hg : g ∈ shiftLinks p.1 p.2
    · have hwq : wq W (n + 2) (n + 2 + 4 * n) g p =
          (1 + (dOrigin p.2 : ℝ)) ^ (n + 2 + 4 * n) * (cNorm (W.a p.2) p.2 (n + 2)).toReal :=
        if_pos ((mem_shiftLinks _ _ _).1 hg)
      rw [hwq, Finset.sum_congr rfl (g := fun _ : Fin n → Link ℤ => qT N n g u u' * ((1 + (dOrigin p.2 : ℝ)) ^ (n + 2) *
          (cNorm (W.a p.2) p.2 (n + 2)).toReal)) fun fs hfs => by simp only [bT, hg, hfs, and_self, if_true],
        Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset_const]
      have hcard : ((shiftLinks p.1 p.2).card : ℝ) ≤ 64 * (1 + (dOrigin p.2 : ℝ)) ^ 4 :=
        (Nat.cast_le.2 Finset.card_image_le).trans (card_le_ball_CriticalField p.2)
      have hcard' : (((shiftLinks p.1 p.2).card ^ n : ℕ) : ℝ) ≤ (64 * (1 + (dOrigin p.2 : ℝ)) ^ 4) ^ n := by
        push_cast
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _
      calc (((shiftLinks p.1 p.2).card ^ n : ℕ) : ℝ) * (qT N n g u u' * ((1 + (dOrigin p.2 : ℝ)) ^ (n + 2) *
            (cNorm (W.a p.2) p.2 (n + 2)).toReal))
          ≤ (64 * (1 + (dOrigin p.2 : ℝ)) ^ 4) ^ n * (qT N n g u u' * ((1 + (dOrigin p.2 : ℝ)) ^ (n + 2) *
            (cNorm (W.a p.2) p.2 (n + 2)).toReal)) := by gcongr
        _ = _ := by rw [mul_pow, ← pow_mul, pow_add _ (n + 2)]; ring
    · rw [Finset.sum_eq_zero fun fs _ => by simp only [bT, hg, false_and, if_false]]
      exact mul_nonneg (by positivity) (wq_nonneg _ _ _ _ _)

theorem summable_T (W : LocalTerms N c Cj) (X : Lie N) (hX : ‖X‖ = 1) (g g' : Link ℤ) (u u' : Lie N) (n : ℕ) :
    Summable (Function.uncurry (Tpf (n := n) W g g' u u' (magA1 X))) :=
  Summable.of_norm_bounded (summable_bT W g u u' n) fun x => by
    rw [Real.norm_eq_abs]; exact abs_T_le W X hX g g' u u' n x

/-- **`Λ` of a sum of jets.** -/
theorem lam_tsum {ι : Type} {m : ℕ} (hm : 0 < m) (D : ι → (k : ℕ) → (Fin k → Link ℤ) → (Fin k → Lie N) → ℝ)
    (L₀ : Finset (Link ℤ)) (dirs : Fin m → Field ℤ (Lie N) × Field ℤ (Lie N))
    (hD : ∀ k, 1 ≤ k → ∀ ls Zs, Summable fun i => D i k ls Zs) :
    ∑' i, Lam (D i) L₀ dirs = Lam (fun k ls Zs => ∑' i, D i k ls Zs) L₀ dirs := by
  unfold Lam
  rw [Summable.tsum_finsetSum fun c _ => summable_sum fun ls _ => hD _ (c.length_pos hm) _ _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Summable.tsum_finsetSum fun ls _ => hD _ (c.length_pos hm) _ _]

theorem lam_congr {m : ℕ} (hm : 0 < m) {J J' : (k : ℕ) → (Fin k → Link ℤ) → (Fin k → Lie N) → ℝ}
    (h : ∀ k, 1 ≤ k → ∀ ls Zs, J k ls Zs = J' k ls Zs) (L₀ : Finset (Link ℤ))
    (dirs : Fin m → Field ℤ (Lie N) × Field ℤ (Lie N)) : Lam J L₀ dirs = Lam J' L₀ dirs := by
  unfold Lam
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ls _ => h _ (c.length_pos hm) _ _

theorem actionForms_zero_apply {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {k : ℕ} (hk : 1 ≤ k)
    (ls : Fin k → Link ℤ) (Zs : Fin k → Lie N) :
    actionForms W 0 k ls Zs = ∑' t, derivForm (fT (W 0).toLocalTerms t) (shiftLinks t.1 t.2) k ls Zs := by
  rw [actionForms, dif_pos hk, dif_pos (Nat.succ_pos q)]
  exact coverForm_apply' (W 0).toLocalTerms k hk ls Zs

theorem summable_derivForm_apply (W : LocalTerms N c Cj) {k : ℕ} (hk : 1 ≤ k) (ls : Fin k → Link ℤ)
    (Zs : Fin k → Lie N) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) => derivForm (fT W t) (shiftLinks t.1 t.2) k ls Zs :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Lie N) ℝ Zs).summable (summable_derivForm W k hk ls)

/-- **The coefficients of the second derivative of `W₀` along `U^{(t)}`.** -/
theorem hess_coeff {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (X : Lie N) (hX : ‖X‖ = 1)
    (g g' : Link ℤ) (u u' : Lie N) (n : ℕ) :
    taylorCoeff n (fun t => actionHess (W 0).toLocalTerms (magField X t) g g' u u') =
      (n.factorial : ℝ)⁻¹ * ∑' fs : Fin n → Link ℤ, Lam (fun k ls Zs => actionForms W 0 k ls Zs)
        (L0Z g g' fs) (tdirsZ g g' u u' fs fun i => magA1 X (fs i)) := by
  set W0 := (W 0).toLocalTerms
  have hA : (fun t => actionHess W0 (magField X t) g g' u u') =
      fun t => ∑' p : Pt ℤ × Finset (Link ℤ), hcurve (fT W0 p) g g' u u' (magA1 X) t := by
    funext t
    rw [show magField X t = expMul (t • magA1 X) 1 from funext fun e => by
      rw [YMFlow.Lib.Taylor.magField_eq_expMul]; simp [expMul]]
    rfl
  rw [hA, taylor_tsum W0 X hX, tsum_congr fun p => taylor_term_tsum W0 p g g' u u' (magA1 X) n, tsum_mul_left]
  congr 1
  have hS := summable_T W0 X hX g g' u u' n
  have h1 : ∀ p : Pt ℤ × Finset (Link ℤ), ∀ fs : Fin n → Link ℤ,
      Lam (fun k ls Zs => derivForm (fT W0 p) (shiftLinks p.1 p.2) k ls Zs) (L0Z g g' fs)
        (tdirsZ g g' u u' fs fun i => magA1 X (fs i)) = Tpf W0 g g' u u' (magA1 X) p fs := fun _ _ => rfl
  simp only [h1]
  rw [← hS.tsum_comm]
  refine tsum_congr fun fs => ?_
  unfold Tpf
  rw [lam_tsum (by omega) _ _ _ fun k hk ls Zs => summable_derivForm_apply W0 hk ls Zs]
  exact lam_congr (by omega) (fun k hk ls Zs => (actionForms_zero_apply W hk ls Zs).symm) _ _

/-- **`𝒦` in the jets of `W₀`.** -/
theorem kcoarse_eq {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (X : Lie N) (hX : ‖X‖ = 1) (n : Fin 3)
    (y y' : Pt ℤ) (a a' : CellIdx 1 N) :
    Kcoarse (W 0) X n y y' a a' = ((n : ℕ).factorial : ℝ)⁻¹ * ∑' fs : Fin n → Link ℤ,
      Lam (fun k ls Zs => actionForms W 0 k ls Zs) (L0Z (y, a.2.1) (y', a'.2.1) fs)
        (tdirsZ (y, a.2.1) (y', a'.2.1) (lieBasis N a.2.2) (lieBasis N a'.2.2) fs fun i => magA1 X (fs i)) := by
  have hl : ∀ (z : Pt ℤ) (b : CellIdx 1 N), b.link z = (z, b.2.1) := fun z b =>
    Prod.ext (funext fun α => by simp [CellIdx.link]) rfl
  rw [← hess_coeff W X hX]
  simp only [Kcoarse, tKernelOf, hl]

end YMFlow.M2.Proofs.FixedField.S4
