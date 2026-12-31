module

public import KPZ.Proofs.SHF.Stationary.Proposition.Basic
import KPZ.Proofs.SHF.Stationary.Proposition.Close

/-!
# (e.close) uniformly in `k`: `Θ(λ, ς) → 0`

`04-stationary.tex:142-146`: under (e.hypH) along `φ` for a set `F ∋ s`, for `t > s` and
`g ≥ 0` continuous with compact support, `sup_k P[|ν^{(k)}_t(g) - Γ^{(k)}_ς| > λ] → 0` as
`ς → 0`, where `Γ^{(k)}_ς = (ν^{(k)}_s •_ς 𝒵^{(k)}_{s+ς,t})(g)` is the expression (e.J) with
one piece `(ς, s + ς, t)`, whose time `t_Γ = t - s` does not depend on `ς`. This is
`close_bound` (Corollary 3.3(ii)) with the uniform tightness of Lemma 4.5(i); conditional on
`Pieces.Stmt` (Lemma 4.5).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

variable {η : Mollifier}

/-- The one-piece list `[(ς, s + ς, t)]` is admissible after `s`. -/
theorem isPieceList_one {s : ℝ≥0} {ς t : ℝ} (hς : 0 < ς) (hst : (s : ℝ) + ς < t) :
    IsPieceList s [(ς, (s : ℝ) + ς, t)] := by
  refine ⟨Or.inl rfl, ?_, List.pairwise_singleton _ _⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact ⟨hς, by simp only; linarith, hst⟩

/-- Its time is `t - s`. -/
theorem piecesTime_one (s ς t : ℝ) : piecesTime [(ς, s + ς, t)] = t - s := by
  simp only [piecesTime, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

/-- The real inequality choosing `ς₀`: if `ς ≤ 2 e^{-M}` with `M = 2 n² C/(λ² ε)`, then
`n²/λ² · C/(1 + log(2/ς)) ≤ ε/2`. -/
theorem close_choice {C n lam ε ς : ℝ} (hC : 0 < C) (hn : 0 < n) (hlam : 0 < lam)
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

/-- **(e.close), uniformly in `k`**, conditional on Lemma 4.5. -/
public theorem close_uniform (hP : Pieces.Stmt)
    {S : StationarySequence η (unitLength η (thetaStar η))} (hS : IsSeq S) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {F : Set ℝ≥0} {s : ℝ≥0} (hs : s ∈ F) {J : Type}
    {Yk : ∀ k, J → S.Ω (φ k) → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω} {Y : J → Ω → ℝ}
    (hZ : IsRandomFlow Z)
    (hyp : FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim (Yk k) (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (Sum.elim Y (basicObsOn F ν Z)))
    {t : ℝ} (hst : (s : ℝ) < t) (g : C_c(Plane, ℝ)) (hg : ∀ x, 0 ≤ g x)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ ς₀ : ℝ, 0 < ς₀ ∧ ∀ ς : ℝ, 0 < ς → ς ≤ ς₀ → ∀ k,
      S.P (φ k) {ω | lam < |measurePairing (S.measure (φ k) t ω) g -
        piecesValue (fun t => S.measure (φ k) t) (S.kernels (φ k)) s
          [(ς, (s : ℝ) + ς, t)] g ω|} ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hcl⟩ := close_bound η
  obtain ⟨hi, -⟩ := hP η S hS.v_le hS.side_ge φ hφ F s hs J Yk Ω P ν Z Y hZ hyp g hg
  have hts : 0 < t - s := sub_pos.2 hst
  -- the uniform tightness of `Γ`
  have ht := hi (t - s) (t - s) hts le_rfl
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 ht) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.2 (half_pos hε))
  set n : ℕ := max N (Nat.ceil lam) with hn_def
  have hn_lam : lam ≤ n := (Nat.le_ceil lam).trans (by exact_mod_cast le_max_right _ _)
  have hn0 : 0 < (n : ℝ) := hlam.trans_le hn_lam
  set ς₀ := min (min 2 (2 * (t - s) / 3))
    (2 * Real.exp (-(2 * (n : ℝ) ^ 2 * C / (lam ^ 2 * ε)))) with hς₀
  refine ⟨ς₀, by positivity, fun ς hς hςle k => ?_⟩
  have hς2 : ς ≤ 2 := hςle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hςt : 3 * ς / 2 ≤ t - s := by
    have := hςle.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hςe := hςle.trans (min_le_right _ _)
  -- the data of the `k`-th equation
  have hd := eps_eq S (φ k)
  have hH := S.stationary (φ k)
  rw [hd] at hH
  have hbound := hcl (S.v (φ k)) (S.side (φ k)) (S.v_pos _) (hS.v_le _) (hS.side_ge _)
    (S.Ω (φ k)) (S.P (φ k)) (S.ξ (φ k)) (S.H (φ k)) (S.white _) hH
    (unitLength η (thetaStar η)) s ς t hς hς2 hςt g hg lam n hlam hn_lam
  have hk : S.P (φ k) {ω | (n : ℝ≥0∞) < piecesENN (fun t => S.measure (φ k) t) (S.kernels (φ k))
      s [(ς, (s : ℝ) + ς, t)] g ω} ≤ ENNReal.ofReal (ε / 2) := by
    refine le_trans ?_ (hN n (le_max_left _ _))
    refine le_trans ?_ (le_iSup _ k)
    refine le_trans ?_ (le_iSup _ [(ς, (s : ℝ) + ς, t)])
    refine le_trans ?_ (le_iSup _ ⟨isPieceList_one hς (by linarith), ?_⟩)
    · exact le_rfl
    · rw [piecesTime_one]
      exact ⟨le_rfl, le_rfl⟩
  have hsmall := close_choice hC hn0 hlam hε hς hςe
  calc S.P (φ k) {ω | lam < |measurePairing (S.measure (φ k) t ω) g -
        piecesValue (fun t => S.measure (φ k) t) (S.kernels (φ k)) s
          [(ς, (s : ℝ) + ς, t)] g ω|}
      ≤ S.P (φ k) {ω | (n : ℝ≥0∞) < piecesENN (fun t => S.measure (φ k) t) (S.kernels (φ k))
          s [(ς, (s : ℝ) + ς, t)] g ω} +
        ENNReal.ofReal ((n : ℝ) ^ 2 / lam ^ 2 * (C / (1 + Real.log (2 / ς)))) := by
        rw [← ENNReal.ofReal_natCast]
        convert hbound using 4 <;> simp [StationarySequence.kernels, hd, piecesValue, piecesENN,
          piecesIntegral, StationarySequence.measure]
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end KPZ.SHF.StationaryProof
