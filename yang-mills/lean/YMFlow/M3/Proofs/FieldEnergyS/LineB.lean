module

public import YMFlow.M3.Proofs.FieldEnergyS.Clause2
public import YMFlow.M3.Proofs.FieldEnergyS.Clause1G

/-!
# l.fieldenergy, stage A6: the lines decay (`LB` for `lineCoef`)

A term of `[tⁿ](Π_𝔨𝒢^𝒯Π_𝔨*)(i,j)` is `Σ_{k,l} [tᵃ]Π(i,k) [t^{a'}]𝒢^𝒯(k,l) [t^{a''}]Π(j,l)` with
`|[tᵃ]Π(i,k)| ≤ Q(1+|i|)^a e^{-r|i-k|}`, `|[t^{a'}]𝒢^𝒯(k,l)| ≤ D(1+|k|)^M e^{-γ|k-l|}`: by the triangle inequality the
summand is at most `K (1+|i|)^{a+M}(1+|j|)^{a''} e^{-μ|i-j|} F(k) G(l)`, `F`, `G` summable (`line_term_le`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε cW : ℝ} {CjW : ℕ → ℝ}

/-- `[tⁿ]𝒢^𝒯` extended by zero decays. -/
theorem treeInvExt_PD {K : Construction N ε} {W0 : LocalAction N cW CjW} {X : Lie N} (hX : ‖X‖ = 1)
    {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0) (n : ℕ) :
    ∃ D : ℝ, ∃ M : ℕ, ∃ γ : ℝ, 0 ≤ D ∧ 0 < γ ∧ ∀ i j : FLab N,
      |treeInvExt K W0 X G0 n i j| ≤ D * (1 + (pdist i.1.1 0 : ℝ)) ^ M * Real.exp (-(γ * pdist i.1.1 j.1.1)) := by
  obtain ⟨D, M, a, hD, ha, h⟩ := treeInvCoef_PD hX hG0 n
  refine ⟨D, M, a, hD, ha, fun i j => ?_⟩
  unfold treeInvExt
  split_ifs with h'
  · exact h ⟨i, h'.1⟩ ⟨j, h'.2⟩
  · rw [abs_zero]
    have : (0 : ℝ) ≤ pdist i.1.1 0 := Nat.cast_nonneg _
    positivity

/-- Sums over the labels of `e^{-a|y - x|}`. -/
theorem hasSum_row_lab (y : Pt ℤ) {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : FLab N => (1 + (pdist y k.1.1 : ℝ)) ^ 0 * Real.exp (-(a * pdist y k.1.1)))
      (YMFlow.Lib.Series.sumS 0 a * YMFlow.Lib.Critical.cF N) := by
  have h := YMFlow.Lib.Critical.hasSum_lab (N := N) (fun x => by positivity) (YMFlow.Lib.Series.summable_row ha 0 y)
  rwa [YMFlow.Lib.Series.tsum_row] at h

/-- The bound of a triple product with decays. -/
theorem triple_le {x u v : ℝ} {Q1 D Q2 r1 γ r2 : ℝ} {a M a'' : ℕ} (hQ1 : 0 ≤ Q1) (hD : 0 ≤ D) (hQ2 : 0 ≤ Q2)
    (hr1 : 0 < r1) (hγ : 0 < γ) (hr2 : 0 < r2) (i k l j : Pt ℤ)
    (hx : |x| ≤ Q1 * (1 + (pdist i 0 : ℝ)) ^ a * Real.exp (-(r1 * pdist i k)))
    (hu : |u| ≤ D * (1 + (pdist k 0 : ℝ)) ^ M * Real.exp (-(γ * pdist k l)))
    (hv : |v| ≤ Q2 * (1 + (pdist j 0 : ℝ)) ^ a'' * Real.exp (-(r2 * pdist j l))) :
    |x * u * v| ≤ (Q1 * D * Q2 * YMFlow.Lib.Series.powA M (min (min r1 γ) r2 / 2)) *
      (1 + (pdist i 0 : ℝ)) ^ (a + M) * (1 + (pdist j 0 : ℝ)) ^ a'' *
      Real.exp (-(min (min r1 γ) r2 / 2 * pdist i j)) *
      ((1 + (pdist i k : ℝ)) ^ 0 * Real.exp (-(min (min r1 γ) r2 / 2 / 2 * pdist i k))) *
      ((1 + (pdist j l : ℝ)) ^ 0 * Real.exp (-(min (min r1 γ) r2 / 2 * pdist j l))) := by
  set μ := min (min r1 γ) r2 / 2
  have hμ0 : 0 < μ := by positivity
  have hμ1 : 2 * μ ≤ r1 := by simp only [μ]; linarith [min_le_left (min r1 γ) r2, min_le_left r1 γ]
  have hμ2 : 2 * μ ≤ γ := by simp only [μ]; linarith [min_le_left (min r1 γ) r2, min_le_right r1 γ]
  have hμ3 : 2 * μ ≤ r2 := by simp only [μ]; linarith [min_le_right (min r1 γ) r2]
  have dik : (0 : ℝ) ≤ pdist i k := Nat.cast_nonneg _
  have dkl : (0 : ℝ) ≤ pdist k l := Nat.cast_nonneg _
  have djl : (0 : ℝ) ≤ pdist j l := Nat.cast_nonneg _
  have dij : (0 : ℝ) ≤ pdist i j := Nat.cast_nonneg _
  have di : (0 : ℝ) ≤ pdist i 0 := Nat.cast_nonneg _
  have dj : (0 : ℝ) ≤ pdist j 0 := Nat.cast_nonneg _
  have dk : (0 : ℝ) ≤ pdist k 0 := Nat.cast_nonneg _
  have t1 := pdist_tri i k j
  have t2 := pdist_tri k l j
  have t3 : (pdist l j : ℝ) = pdist j l := by rw [YMFlow.Lib.LatticeSym.pdist_comm' l j]
  have t4 : (pdist k 0 : ℝ) ≤ pdist i k + pdist i 0 := by
    have h := pdist_tri k i 0
    rw [YMFlow.Lib.LatticeSym.pdist_comm' k i] at h
    linarith
  have hk : (1 + (pdist k 0 : ℝ)) ^ M ≤ (1 + (pdist i 0 : ℝ)) ^ M * (1 + (pdist i k : ℝ)) ^ M := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) M
  have hPE := YMFlow.Lib.Series.pow_exp_le M hμ0 dik
  have hexp : Real.exp (-(r1 * pdist i k)) * Real.exp (-(γ * pdist k l)) * Real.exp (-(r2 * pdist j l)) ≤
      Real.exp (-(μ * pdist i j)) * Real.exp (-(μ * pdist i k)) * Real.exp (-(μ * pdist j l)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hpA := YMFlow.Lib.Series.powA_nonneg M hμ0
  rw [abs_mul, abs_mul]
  calc |x| * |u| * |v| ≤ (Q1 * (1 + (pdist i 0 : ℝ)) ^ a * Real.exp (-(r1 * pdist i k))) *
        (D * ((1 + (pdist i 0 : ℝ)) ^ M * (1 + (pdist i k : ℝ)) ^ M) * Real.exp (-(γ * pdist k l))) *
        (Q2 * (1 + (pdist j 0 : ℝ)) ^ a'' * Real.exp (-(r2 * pdist j l))) := by
        refine mul_le_mul (mul_le_mul hx (hu.trans ?_) (abs_nonneg _) (by positivity)) hv (abs_nonneg _)
          (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hD) (Real.exp_pos _).le
    _ = (Q1 * D * Q2) * (1 + (pdist i 0 : ℝ)) ^ a * (1 + (pdist i 0 : ℝ)) ^ M * (1 + (pdist j 0 : ℝ)) ^ a'' *
        (1 + (pdist i k : ℝ)) ^ M *
        (Real.exp (-(r1 * pdist i k)) * Real.exp (-(γ * pdist k l)) * Real.exp (-(r2 * pdist j l))) := by ring
    _ ≤ (Q1 * D * Q2) * (1 + (pdist i 0 : ℝ)) ^ a * (1 + (pdist i 0 : ℝ)) ^ M * (1 + (pdist j 0 : ℝ)) ^ a'' *
        (1 + (pdist i k : ℝ)) ^ M *
        (Real.exp (-(μ * pdist i j)) * Real.exp (-(μ * pdist i k)) * Real.exp (-(μ * pdist j l))) := by
        gcongr
    _ = (Q1 * D * Q2) * (1 + (pdist i 0 : ℝ)) ^ a * (1 + (pdist i 0 : ℝ)) ^ M * (1 + (pdist j 0 : ℝ)) ^ a'' *
        Real.exp (-(μ * pdist i j)) * ((1 + (pdist i k : ℝ)) ^ M * Real.exp (-(μ * pdist i k))) *
        Real.exp (-(μ * pdist j l)) := by ring
    _ ≤ (Q1 * D * Q2) * (1 + (pdist i 0 : ℝ)) ^ a * (1 + (pdist i 0 : ℝ)) ^ M * (1 + (pdist j 0 : ℝ)) ^ a'' *
        Real.exp (-(μ * pdist i j)) * (YMFlow.Lib.Series.powA M μ * Real.exp (-(μ / 2 * pdist i k))) *
        Real.exp (-(μ * pdist j l)) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- **A term of a line.** -/
theorem line_term_le {K : Construction N ε} {W0 : LocalAction N cW CjW} {X : Lie N} (hX : ‖X‖ = 1)
    {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0)
    {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ} {G : GaugeKernels ℤ N T}
    (hb : 0 < K.b) (htg : tg.IsRepOn (InCoarseZ K.b) (InCellB K.b)) (hG : IsGaugeCondOn coarse tg δ c C G)
    (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ0 : 0 < δ) (a a' a'' : ℕ) :
    ∃ Cl : ℝ, ∃ p : ℕ, ∃ μ : ℝ, 0 ≤ Cl ∧ 0 < μ ∧ ∀ i j : FLab N,
      |∑' k : FLab N, ∑' l : FLab N,
        insertCoef (fun U => gaugeProjZ tg G K.b U i k) a (magTildeA1 K.b X) * treeInvExt K W0 X G0 a' k l *
          insertCoef (fun U => gaugeProjZ tg G K.b U j l) a'' (magTildeA1 K.b X)| ≤
        Cl * (1 + (pdist i.1.1 0 : ℝ) + pdist j.1.1 0) ^ p * Real.exp (-(μ * pdist i.1.1 j.1.1)) := by
  obtain ⟨Q1, hQ1, h1⟩ := ins_Pi_le hb htg hG hN hc H hδ0 X hX a
  obtain ⟨Q2, hQ2, h2⟩ := ins_Pi_le hb htg hG hN hc H hδ0 X hX a''
  obtain ⟨D, M, γ, hD, hγ, hT⟩ := treeInvExt_PD hX hG0 a'
  have hr1 : 0 < rt c a / 2 := half_pos (rt_pos hc a)
  have hr2 : 0 < rt c a'' / 2 := half_pos (rt_pos hc a'')
  set μ := min (min (rt c a / 2) γ) (rt c a'' / 2) / 2
  have hμ : 0 < μ := by positivity
  set K0 := Q1 * D * Q2 * YMFlow.Lib.Series.powA M μ
  have hK0 : 0 ≤ K0 := mul_nonneg (by positivity) (YMFlow.Lib.Series.powA_nonneg M hμ)
  set SF := YMFlow.Lib.Series.sumS 0 (μ / 2) * YMFlow.Lib.Critical.cF N
  set SG := YMFlow.Lib.Series.sumS 0 μ * YMFlow.Lib.Critical.cF N
  have hSF : 0 ≤ SF := mul_nonneg (YMFlow.Lib.Series.sumS_nonneg _ _) (cF_nonneg N)
  have hSG : 0 ≤ SG := mul_nonneg (YMFlow.Lib.Series.sumS_nonneg _ _) (cF_nonneg N)
  refine ⟨K0 * SF * SG, a + M + a'', μ, by positivity, hμ, fun i j => ?_⟩
  set x := fun p : FLab N × FLab N =>
    insertCoef (fun U => gaugeProjZ tg G K.b U i p.1) a (magTildeA1 K.b X) * treeInvExt K W0 X G0 a' p.1 p.2 *
      insertCoef (fun U => gaugeProjZ tg G K.b U j p.2) a'' (magTildeA1 K.b X) with hx_def
  set F : FLab N → ℝ := fun k => (1 + (pdist i.1.1 k.1.1 : ℝ)) ^ 0 * Real.exp (-(μ / 2 * pdist i.1.1 k.1.1))
  set Gl : FLab N → ℝ := fun l => (1 + (pdist j.1.1 l.1.1 : ℝ)) ^ 0 * Real.exp (-(μ * pdist j.1.1 l.1.1))
  have hF := hasSum_row_lab (N := N) i.1.1 (half_pos hμ)
  have hGl := hasSum_row_lab (N := N) j.1.1 hμ
  have hF0 : ∀ k, 0 ≤ F k := fun k => by positivity
  have hG0' : ∀ l, 0 ≤ Gl l := fun l => by positivity
  have hFG : HasSum (fun p : FLab N × FLab N => F p.1 * Gl p.2) (SF * SG) :=
    HasSum.mul (f := F) (g := Gl) hF hGl
      (Summable.mul_of_nonneg (f := F) (g := Gl) hF.summable hGl.summable hF0 hG0')
  set B : ℝ := K0 * (1 + (pdist i.1.1 0 : ℝ)) ^ (a + M) * (1 + (pdist j.1.1 0 : ℝ)) ^ a'' *
    Real.exp (-(μ * pdist i.1.1 j.1.1))
  have hB0 : 0 ≤ B := by
    have : (0 : ℝ) ≤ pdist i.1.1 0 := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ pdist j.1.1 0 := Nat.cast_nonneg _
    positivity
  have hpt : ∀ p : FLab N × FLab N, |x p| ≤ B * (F p.1 * Gl p.2) := by
    intro p
    have h := triple_le hQ1 hD hQ2 hr1 hγ hr2 i.1.1 p.1.1.1 p.2.1.1 j.1.1 (h1 i p.1) (hT p.1 p.2) (h2 j p.2)
    refine h.trans (le_of_eq ?_)
    simp only [B, F, Gl, K0, μ]
    ring
  have hxs : Summable fun p => |x p| :=
    ((hFG.summable.mul_left B)).of_nonneg_of_le (fun _ => abs_nonneg _) hpt
  have hxs' : Summable x := hxs.of_abs
  have hit : ∑' k : FLab N, ∑' l : FLab N, x (k, l) = ∑' p, x p := (hxs'.tsum_prod).symm
  have e1 : |∑' p, x p| ≤ ∑' p, |x p| := by
    have := norm_tsum_le_tsum_norm (f := x) (by simpa [Real.norm_eq_abs] using hxs)
    simpa [Real.norm_eq_abs] using this
  have e2 : ∑' p, |x p| ≤ B * (SF * SG) := by
    rw [← hFG.tsum_eq, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hpt hxs (hFG.summable.mul_left B)
  have hpoly : (1 + (pdist i.1.1 0 : ℝ)) ^ (a + M) * (1 + (pdist j.1.1 0 : ℝ)) ^ a'' ≤
      (1 + (pdist i.1.1 0 : ℝ) + pdist j.1.1 0) ^ (a + M + a'') := by
    have di : (0 : ℝ) ≤ pdist i.1.1 0 := Nat.cast_nonneg _
    have dj : (0 : ℝ) ≤ pdist j.1.1 0 := Nat.cast_nonneg _
    rw [pow_add (1 + (pdist i.1.1 0 : ℝ) + pdist j.1.1 0)]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (by positivity) (by positivity)
  change |∑' k : FLab N, ∑' l : FLab N, x (k, l)| ≤ _
  rw [hit]
  refine (e1.trans e2).trans ?_
  have hE := (Real.exp_pos (-(μ * pdist i.1.1 j.1.1))).le
  calc B * (SF * SG) = K0 * SF * SG * ((1 + (pdist i.1.1 0 : ℝ)) ^ (a + M) * (1 + (pdist j.1.1 0 : ℝ)) ^ a'') *
        Real.exp (-(μ * pdist i.1.1 j.1.1)) := by simp only [B]; ring
    _ ≤ K0 * SF * SG * (1 + (pdist i.1.1 0 : ℝ) + pdist j.1.1 0) ^ (a + M + a'') *
        Real.exp (-(μ * pdist i.1.1 j.1.1)) := by gcongr

/-- The form of the line bounds for one kernel. -/
def LBf (F : FLab N → FLab N → ℝ) : Prop :=
  ∃ C : ℝ, ∃ p : ℕ, ∃ a : ℝ, 0 ≤ C ∧ 0 < a ∧ ∀ i j : FLab N,
    |F i j| ≤ C * (1 + (pdist i.1.1 0 : ℝ) + pdist j.1.1 0) ^ p * Real.exp (-(a * pdist i.1.1 j.1.1))

theorem LBf.zero : LBf (N := N) fun _ _ => 0 :=
  ⟨0, 0, 1, le_rfl, one_pos, fun _ _ => by simp⟩

theorem LBf.add {F F' : FLab N → FLab N → ℝ} (h : LBf F) (h' : LBf F') : LBf fun i j => F i j + F' i j := by
  obtain ⟨C, p, a, hC, ha, hF⟩ := h
  obtain ⟨C', p', a', hC', ha', hF'⟩ := h'
  refine ⟨C + C', max p p', min a a', by positivity, lt_min ha ha', fun i j => ?_⟩
  have di : (0 : ℝ) ≤ pdist i.1.1 0 := Nat.cast_nonneg _
  have dj : (0 : ℝ) ≤ pdist j.1.1 0 := Nat.cast_nonneg _
  have dij : (0 : ℝ) ≤ pdist i.1.1 j.1.1 := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + (pdist i.1.1 0 : ℝ) + pdist j.1.1 0 := by linarith
  have e1 := pow_le_pow_right₀ h1 (le_max_left p p')
  have e2 := pow_le_pow_right₀ h1 (le_max_right p p')
  have f1 : Real.exp (-(a * pdist i.1.1 j.1.1)) ≤ Real.exp (-(min a a' * pdist i.1.1 j.1.1)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left a a'])
  have f2 : Real.exp (-(a' * pdist i.1.1 j.1.1)) ≤ Real.exp (-(min a a' * pdist i.1.1 j.1.1)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right a a'])
  calc |F i j + F' i j| ≤ |F i j| + |F' i j| := abs_add_le _ _
    _ ≤ C * (1 + (pdist i.1.1 0 : ℝ) + pdist j.1.1 0) ^ max p p' * Real.exp (-(min a a' * pdist i.1.1 j.1.1)) +
        C' * (1 + (pdist i.1.1 0 : ℝ) + pdist j.1.1 0) ^ max p p' * Real.exp (-(min a a' * pdist i.1.1 j.1.1)) := by
        refine add_le_add ((hF i j).trans ?_) ((hF' i j).trans ?_)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left e1 hC) f1 (Real.exp_pos _).le (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left e2 hC') f2 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem LBf.sum {ι : Type*} (s : Finset ι) {F : ι → FLab N → FLab N → ℝ} (h : ∀ x ∈ s, LBf (F x)) :
    LBf fun i j => ∑ x ∈ s, F x i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LBf.zero (N := N))
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem LBf.ite (P : Prop) [Decidable P] {F : FLab N → FLab N → ℝ} (h : P → LBf F) :
    LBf fun i j => if P then F i j else 0 := by
  by_cases hP : P
  · simpa [hP] using h hP
  · simpa [hP] using (LBf.zero (N := N))

/-- **The lines decay.** -/
theorem lineCoef_LB {K : Construction N ε} {W0 : LocalAction N cW CjW} {X : Lie N} (hX : ‖X‖ = 1)
    {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0)
    {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ} {G : GaugeKernels ℤ N T}
    (hb : 0 < K.b) (htg : tg.IsRepOn (InCoarseZ K.b) (InCellB K.b)) (hG : IsGaugeCondOn coarse tg δ c C G)
    (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ0 : 0 < δ) :
    LB (lineCoef K W0 X tg G G0) := by
  intro n
  have h : LBf (lineCoef K W0 X tg G G0 n) := by
    unfold lineCoef
    refine LBf.sum _ fun a _ => LBf.sum _ fun a' _ => LBf.ite _ fun _ => ?_
    obtain ⟨Cl, p, μ, hCl, hμ, hl⟩ := line_term_le hX hG0 hb htg hG hN hc H hδ0 a a' (n - a - a')
    exact ⟨Cl, p, μ, hCl, hμ, hl⟩
  exact h

end YMFlow.M3.Proofs.FieldEnergyS
