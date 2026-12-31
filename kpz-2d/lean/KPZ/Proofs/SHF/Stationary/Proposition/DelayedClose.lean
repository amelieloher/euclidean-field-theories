module

public import KPZ.Proofs.SHF.Stationary.Proposition.Basic
public import KPZ.Proofs.SHF.Stationary.Proposition.DelayedHeat
import KPZ.Proofs.SHF.Stationary.Proposition.CloseUniform

/-!
# Proposition 4.1 of the SHF paper, Step 6: the three bounds before the limit

`paper-shf/sections/04-stationary.tex:172-190` (Step 6). For `0 ≤ s < t`, `g ≥ 0` in `C_c`, write
`Γ^{(k)}_{a,b} = (ν^{(k)}_s •_b 𝒵^{(k)}_{s+a,t})(g)` (the expression (e.J) with one piece
`(b, s + a, t)` after `s`). For `0 < ς ≤ σ ≤ min(2(t-s)/3, 1)` the paper compares `ν^{(k)}_t(g)` with
`Γ^{(k)}_{0,ς}` through `Γ^{(k)}_{σ,σ}` and `Γ^{(k)}_{σ,ς+σ}`:

1. `sup_k P[|ν^{(k)}_t(g) - Γ^{(k)}_{σ,σ}| > λ] ≤ Θ(λ, σ)`: (e.close) at the time `s`
   (`close_uniform`);
2. `sup_k P[|Γ^{(k)}_{0,ς} - Γ^{(k)}_{σ,ς+σ}| > λ] ≤ Θ'(λ, σ)`, uniformly in `ς`: the removal of
   `J₀` for the delayed noise `W'` and Theorem 3.1, then Lemma 4.5(i) for the tightness of
   `Γ^{(k)}_{σ,ς+σ}` (`t_Γ = t - s + ς ∈ [t-s, t-s+1]`). The bound for one stationary solution is
   the proposition `DelayedRemovalBound` (the analogue of `close_bound` for the delayed noise);
3. `sup_k P[|Γ^{(k)}_{σ,σ} - Γ^{(k)}_{σ,ς+σ}| > λ] ≤ Θ''(λ, ς/σ)`: here (a departure in the
   route, not in the result) the pathwise bound `|Γ_{σ,σ} - Γ_{σ,ς+σ}| ≤ 12 (ς/σ) Γ_{σ,4σ}`
   (`abs_toReal_joinInt_sub_le`) replaces the conditional mean given `𝓗_s`; the tightness of
   `Γ^{(k)}_{σ,4σ}` is Lemma 4.5(i) (`t_Γ = t - s + 3σ ∈ [t-s, 3(t-s)]`), which the paper uses in the
   form (e.unif.M).

With `σ = ς^{1/2}`: `prelimit_close`, `sup_k P[|ν^{(k)}_t(g) - Γ^{(k)}_{0,ς}| > 3λ] ≤ 3ε` for small `ς`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

variable {η : Mollifier}

/-- **The second bound of Step 6 for one stationary solution** (`04-stationary.tex:176-184`): for
the equation in units of `R_*` with `v ≤ 1`, `L ≥ 8`, `0 < ς ≤ σ ≤ 1`, `3σ/2 ≤ t - s`, `g ≥ 0` in
`C_c` and `0 < λ ≤ n`,
`P[|Γ_{0,ς} - Γ_{σ,ς+σ}| > λ] ≤ P[Γ_{σ,ς+σ} > n] + (n/λ)² C/(1 + log(2/σ))`, with
`Γ_{a,b} = (ν_s •_b 𝒵_{s+a,t})(g)`, `ν_u = e^{H_u - F_{R²}(H_0,0)} dx`, and `C = C(ρ)`. In the paper
this is Chebyshev's inequality with `|Γ_{0,ς} - Γ_{σ,ς+σ}| = Γ_{σ,ς+σ} |Ξ - 1|`, where `Ξ` is the
ratio of the removal of `J₀ = [s+ς, s+ς+σ]` for the delayed noise `W'`, and
`E[(Ξ - 1)²] ≤ C/(1 + log(2/σ))` by Theorem 3.1. -/
public def DelayedRemovalBound (η : Mollifier) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (v L : ℝ), 0 < v → v ≤ 1 → 8 ≤ L →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace (ENNReal.ofReal L) → Ω → ℝ) (H : ℝ → Ω → Height),
      IsRegularWhiteNoise (ENNReal.ofReal L) ξ P →
      IsStationarySolution η (refCutoff v) v ξ P H →
    ∀ (R s ς σ t : ℝ), 0 < ς → ς ≤ σ → σ ≤ 1 → 3 * σ / 2 ≤ t - s →
    ∀ g : C_c(Plane, ℝ), (∀ x, 0 ≤ g x) → ∀ lam n : ℝ, 0 < lam → lam ≤ n →
      P {ω | lam < |(joinInt (heightMeasure H R s ω) ς
            (kernelFlow η (refCutoff v) v ξ s t ω) g).toReal -
          (joinInt (heightMeasure H R s ω) (σ + ς)
            (kernelFlow η (refCutoff v) v ξ (s + σ) t ω) g).toReal|} ≤
        P {ω | ENNReal.ofReal n < joinInt (heightMeasure H R s ω) (σ + ς)
            (kernelFlow η (refCutoff v) v ξ (s + σ) t ω) g} +
          ENNReal.ofReal (n ^ 2 / lam ^ 2 * (C / (1 + Real.log (2 / σ))))

/-- The one-piece list `[(b, s + a, t)]` is admissible after `s`. -/
public theorem isPieceList_at {s : ℝ≥0} {a b t : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hat : (s : ℝ) + a < t) : IsPieceList s [(b, (s : ℝ) + a, t)] := by
  refine ⟨Or.inl rfl, ?_, List.pairwise_singleton _ _⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact ⟨hb, by simp only; linarith, hat⟩

/-- Its time is `b + t - (s + a)`. -/
public theorem piecesTime_at (s a b t : ℝ) : piecesTime [(b, s + a, t)] = b + (t - (s + a)) := by
  simp only [piecesTime, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- The expression with one piece is a join. -/
public theorem delayed_piecesENN_one {Ω : Type*} (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) (s : ℝ≥0)
    (b u t : ℝ) (g : C_c(Plane, ℝ)) (ω : Ω) :
    piecesENN ν Z s [(b, u, t)] g ω = joinInt (ν s ω) b (Z u t ω) g :=
  (joinInt_def _ _ _ _).symm

/-- The uniform tightness of Lemma 4.5(i), in the form used below. -/
theorem tight_bound {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {P : ∀ k, Measure (Ωk k)}
    {s₀ : ℝ≥0} {X : ∀ k, List (ℝ × ℝ × ℝ) → Ωk k → ℝ≥0∞} {a b : ℝ}
    (hi : Tendsto (fun n' : ℕ => ⨆ k, ⨆ (pcs : List (ℝ × ℝ × ℝ))
      (_ : IsPieceList s₀ pcs ∧ piecesTime pcs ∈ Icc a b), P k {ω | (n' : ℝ≥0∞) < X k pcs ω})
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k pcs, IsPieceList s₀ pcs → piecesTime pcs ∈ Icc a b →
      P k {ω | (n : ℝ≥0∞) < X k pcs ω} ≤ ENNReal.ofReal ε := by
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 hi) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine ⟨N, fun n hn k pcs hp ht => le_trans ?_ (hN n hn)⟩
  refine le_trans ?_ (le_iSup _ k)
  refine le_trans ?_ (le_iSup _ pcs)
  exact le_trans le_rfl (le_iSup_of_le ⟨hp, ht⟩ le_rfl)

/-- The measures `ν^{(k)}_s` are s-finite. -/
instance sFinite_measure (S : StationarySequence η (unitLength η (thetaStar η))) (k : ℕ) (u : ℝ)
    (ω : S.Ω k) : SFinite (S.measure k u ω) := by
  unfold StationarySequence.measure heightMeasure
  infer_instance

/-- The choice of `σ = ς^{1/2}`: for `0 < ς ≤ m²` with `0 < m ≤ 1`, `σ = √ς` satisfies `0 < σ ≤ m`,
`ς ≤ σ` and `ς / σ = σ`. -/
theorem sqrt_choice {m ς : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hς : 0 < ς) (hςm : ς ≤ m ^ 2) :
    0 < Real.sqrt ς ∧ Real.sqrt ς ≤ m ∧ ς ≤ Real.sqrt ς ∧ ς / Real.sqrt ς = Real.sqrt ς := by
  have h0 : 0 < Real.sqrt ς := Real.sqrt_pos.2 hς
  have hle : Real.sqrt ς ≤ m := by
    calc Real.sqrt ς ≤ Real.sqrt (m ^ 2) := Real.sqrt_le_sqrt hςm
      _ = m := Real.sqrt_sq hm.le
  have hsq : Real.sqrt ς ^ 2 = ς := Real.sq_sqrt hς.le
  refine ⟨h0, hle, ?_, ?_⟩
  · calc ς = Real.sqrt ς * Real.sqrt ς := by rw [← sq, hsq]
      _ ≤ Real.sqrt ς * 1 := mul_le_mul_of_nonneg_left (hle.trans hm1) h0.le
      _ = Real.sqrt ς := mul_one _
  · rw [div_eq_iff h0.ne', ← sq, hsq]

/-- The real inequality choosing `σ₁` (copied from `CloseUniform.close_choice`): if
`ς ≤ 2 e^{-M}` with `M = 2 n² C/(λ² ε)`, then `n²/λ² · C/(1 + log(2/ς)) ≤ ε/2`. -/
theorem delayed_choice {C n lam ε ς : ℝ} (hC : 0 < C) (hn : 0 < n) (hlam : 0 < lam)
    (hε : 0 < ε) (hς : 0 < ς)
    (h : ς ≤ 2 * Real.exp (-(2 * n ^ 2 * C / (lam ^ 2 * ε)))) :
    n ^ 2 / lam ^ 2 * (C / (1 + Real.log (2 / ς))) ≤ ε / 2 := by
  set M := 2 * n ^ 2 * C / (lam ^ 2 * ε) with hM
  have hM0 : 0 < M := by positivity
  have hlog : M ≤ Real.log (2 / ς) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hς]
    have := Real.exp_neg M
    calc Real.exp M * ς ≤ Real.exp M * (2 * Real.exp (-M)) := by gcongr
      _ = 2 := by rw [Real.exp_neg]; field_simp
  have h1 : C / (1 + Real.log (2 / ς)) ≤ C / M :=
    div_le_div_of_nonneg_left hC.le hM0 (by linarith)
  calc n ^ 2 / lam ^ 2 * (C / (1 + Real.log (2 / ς))) ≤ n ^ 2 / lam ^ 2 * (C / M) := by gcongr
    _ = ε / 2 := by rw [hM]; field_simp

/-- **Step 6 before the limit** (`04-stationary.tex:172-190`): under (e.hypH) along `φ` for a set
`F ∋ s`, for `s < t`, `g ≥ 0` in `C_c`, `λ, ε > 0`, and with the second bound
`DelayedRemovalBound`: for all small `ς > 0` and all `k`,
`P[|ν^{(k)}_t(g) - (ν^{(k)}_s •_ς 𝒵^{(k)}_{s,t})(g)| > 3λ] ≤ 3ε`. -/
public theorem prelimit_close (hrem : DelayedRemovalBound η) (hP : Pieces.Stmt)
    {S : StationarySequence η (unitLength η (thetaStar η))} (hS : IsSeq S) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {F : Set ℝ≥0} {s : ℝ≥0} (hs : s ∈ F) {J : Type}
    {Yk : ∀ k, J → S.Ω (φ k) → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω} {Y : J → Ω → ℝ}
    (hZ : IsRandomFlow Z)
    (hyp : FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim (Yk k) (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (Sum.elim Y (basicObsOn F ν Z)))
    {t : ℝ≥0} (hst : s < t) (g : C_c(Plane, ℝ)) (hg : ∀ x, 0 ≤ g x)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ ς₀ : ℝ, 0 < ς₀ ∧ ∀ ς : ℝ, 0 < ς → ς ≤ ς₀ → ∀ k,
      S.P (φ k) {ω | 3 * lam < |measurePairing (S.measure (φ k) t ω) g -
        piecesValue (fun t => S.measure (φ k) t) (S.kernels (φ k)) s
          [(ς, (s : ℝ), t)] g ω|} ≤ ENNReal.ofReal (3 * ε) := by
  have hst' : (s : ℝ) < t := hst
  set T : ℝ := (t : ℝ) - s with hT
  have hT0 : 0 < T := sub_pos.2 hst'
  obtain ⟨σ₀, hσ₀, hb1⟩ := close_uniform hP hS hφ hs hZ hyp hst' g hg hlam hε
  obtain ⟨hi, -⟩ := hP η S hS.v_le hS.side_ge φ hφ F s hs J Yk Ω P ν Z Y hZ hyp g hg
  obtain ⟨N₂, hN₂⟩ := tight_bound (hi T (T + 1) hT0 (by linarith)) (half_pos hε)
  obtain ⟨N₃, hN₃⟩ := tight_bound (hi T (3 * T) hT0 (by linarith)) hε
  set n₂ : ℕ := max N₂ (Nat.ceil lam) with hn₂
  set n₃ : ℕ := max N₃ 1 with hn₃
  have hn₂lam : lam ≤ n₂ := (Nat.le_ceil lam).trans (by exact_mod_cast le_max_right _ _)
  have hn₂0 : 0 < (n₂ : ℝ) := hlam.trans_le hn₂lam
  have hn₃1 : (1 : ℝ) ≤ n₃ := by exact_mod_cast le_max_right N₃ 1
  obtain ⟨C, hC, hR⟩ := hrem
  set σ₁ := 2 * Real.exp (-(2 * (n₂ : ℝ) ^ 2 * C / (lam ^ 2 * ε))) with hσ₁
  set m := min (min σ₀ σ₁) (min (min 1 (2 * T / 3)) (lam / (12 * n₃))) with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨m ^ 2, by positivity, fun ς hς hςm k => ?_⟩
  obtain ⟨hσ0, hσm, hςσ, hdiv⟩ := sqrt_choice hm0 hm1 hς hςm
  set σ := Real.sqrt ς with hσ
  have hσσ₀ : σ ≤ σ₀ := hσm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσσ₁ : σ ≤ σ₁ := hσm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσ1 : σ ≤ 1 := hσm.trans hm1
  have hσT : 3 * σ / 2 ≤ T := by
    have := hσm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    linarith
  have hσl : 12 * (ς / σ) * n₃ ≤ lam := by
    have h := hσm.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hdiv]
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  -- the three expressions
  set νk := fun t : ℝ≥0 => S.measure (φ k) t
  set A : S.Ω (φ k) → ℝ := fun ω => measurePairing (S.measure (φ k) t ω) g
  set B : S.Ω (φ k) → ℝ := fun ω => piecesValue νk (S.kernels (φ k)) s [(σ, (s : ℝ) + σ, t)] g ω
  set B' : S.Ω (φ k) → ℝ := fun ω =>
    piecesValue νk (S.kernels (φ k)) s [(σ + ς, (s : ℝ) + σ, t)] g ω
  set D : S.Ω (φ k) → ℝ := fun ω => piecesValue νk (S.kernels (φ k)) s [(ς, (s : ℝ), t)] g ω
  have hsub : {ω | 3 * lam < |A ω - D ω|} ⊆
      {ω | lam < |A ω - B ω|} ∪ {ω | lam < |B ω - B' ω|} ∪ {ω | lam < |D ω - B' ω|} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc hω
    have h1 := abs_sub_le (A ω) (B ω) (D ω)
    have h2 := abs_sub_le (B ω) (B' ω) (D ω)
    rw [abs_sub_comm (B' ω) (D ω)] at h2
    linarith [hc.1.1, hc.1.2, hc.2]
  -- bound 1
  have e1 : S.P (φ k) {ω | lam < |A ω - B ω|} ≤ ENNReal.ofReal ε := hb1 σ hσ0 hσσ₀ k
  -- bound 3
  have e3 : S.P (φ k) {ω | lam < |B ω - B' ω|} ≤ ENNReal.ofReal ε := by
    refine le_trans (measure_mono fun ω hω => ?_) (hN₃ n₃ (le_max_left _ _) k
      [(4 * σ, (s : ℝ) + σ, t)] (isPieceList_at (by positivity) hσ0.le (by linarith))
      (by rw [piecesTime_at]; constructor <;> linarith))
    simp only [mem_ofPred_eq] at hω ⊢
    by_contra hc
    rw [not_lt, delayed_piecesENN_one, ← ENNReal.ofReal_natCast] at hc
    have h := abs_toReal_joinInt_sub_le (νk s ω) (S.kernels (φ k) ((s : ℝ) + σ) t ω)
      (show Measurable (⇑g) from g.continuous.measurable) hσ0 hς hςσ (Nat.cast_nonneg n₃) hc
    have hB : B ω = (joinInt (νk s ω) σ (S.kernels (φ k) ((s : ℝ) + σ) t ω) g).toReal := by
      simp only [B, piecesValue, delayed_piecesENN_one]
    have hB' : B' ω =
        (joinInt (νk s ω) (σ + ς) (S.kernels (φ k) ((s : ℝ) + σ) t ω) g).toReal := by
      simp only [B', piecesValue, delayed_piecesENN_one]
    rw [hB, hB'] at hω
    linarith
  -- bound 2
  have e2 : S.P (φ k) {ω | lam < |D ω - B' ω|} ≤ ENNReal.ofReal ε := by
    have hd := eps_eq S (φ k)
    have hH := S.stationary (φ k)
    rw [hd] at hH
    have hbound := hR (S.v (φ k)) (S.side (φ k)) (S.v_pos _) (hS.v_le _) (hS.side_ge _)
      (S.Ω (φ k)) (S.P (φ k)) (S.ξ (φ k)) (S.H (φ k)) (S.white _) hH
      (unitLength η (thetaStar η)) s ς σ t hς hςσ hσ1 hσT g hg lam n₂ hlam hn₂lam
    rw [← hd] at hbound
    have htight : S.P (φ k) {ω | ENNReal.ofReal n₂ < joinInt (heightMeasure (S.H (φ k))
        (unitLength η (thetaStar η)) s ω) (σ + ς)
        (kernelFlow η (S.eps (φ k)) (S.v (φ k)) (S.ξ (φ k)) (s + σ) t ω) g} ≤
        ENNReal.ofReal (ε / 2) := by
      have := hN₂ n₂ (le_max_left _ _) k [(σ + ς, (s : ℝ) + σ, t)]
        (isPieceList_at (by positivity) hσ0.le (by linarith))
        (by rw [piecesTime_at]; constructor <;> linarith)
      rw [ENNReal.ofReal_natCast]
      convert this using 4; simp [StationarySequence.kernels, hd, delayed_piecesENN_one,
        StationarySequence.measure]
    have hsmall := delayed_choice hC hn₂0 hlam hε hσ0 hσσ₁
    calc S.P (φ k) {ω | lam < |D ω - B' ω|}
        ≤ _ := le_of_eq_of_le rfl hbound
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  calc S.P (φ k) {ω | 3 * lam < |A ω - D ω|}
      ≤ S.P (φ k) ({ω | lam < |A ω - B ω|} ∪ {ω | lam < |B ω - B' ω|} ∪
          {ω | lam < |D ω - B' ω|}) := measure_mono hsub
    _ ≤ S.P (φ k) {ω | lam < |A ω - B ω|} + S.P (φ k) {ω | lam < |B ω - B' ω|} +
          S.P (φ k) {ω | lam < |D ω - B' ω|} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε := by gcongr
    _ = ENNReal.ofReal (3 * ε) := by
        rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add (by positivity) hε.le]
        ring_nf

end KPZ.SHF.StationaryProof
