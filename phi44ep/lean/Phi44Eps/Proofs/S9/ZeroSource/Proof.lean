module

public import Phi44Eps.Statements.S9.SourceStatements
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Bounds.Operations
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Bounds.Pairing
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Weights
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Weak.Proof
import Phi44Eps.Proofs.S9.ZeroSource.Limit
import Phi44Eps.Proofs.S9.ZeroSource.Quartic

/-!
# Decay at zero source (Proposition 9.1)

Paper `paper/phi44eps.tex`, line 2733 (`p.src.tree`), proof at lines 2747–2782. The flow is followed from the length `r₁` of Theorem 7.8(iv), which depends on `C_w` only.
-/

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace ZeroSource

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r₁ R₁ : ℝ}

/-- `V_n` in terms of the weights of `μ_{n,R}`: the powers of `R` in (e.src.tree) and (e.src.moments). -/
private theorem exists_prefactor : ∃ X : ℝ, 0 < X ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, IsFlowParam ε g lam → 0 < R → 0 < cutChi ε g lam R → |runningMass ε g lam R - 1| ≤ 1 / 10 →
    cutChi ε g lam R ≤ X * R ^ alphaExp ε ∧
    ∀ n : ℕ, ∃ p : ℝ, 0 ≤ p ∧ p ≤ X ^ (2 * n) * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε)) ∧
      ∀ x : Fin (2 * n) → Site, signedCumulant (cutLaw ε g lam R 0) x = p * shapeWeight ε g lam R x := by
  obtain ⟨m, -, X, hX, hstrip⟩ := Present.exists_strip_bounds
  refine ⟨X, hX, fun {ε g lam R} hp hR hχ hy => ?_⟩
  have h1 : cutChi ε g lam R ≤ X * R ^ alphaExp ε := by
    have h2 := mul_le_mul_of_nonneg_right (hstrip ε g lam R hp hy).2.1 (Real.rpow_nonneg hR.le (alphaExp ε))
    rw [scaledChi, Real.rpow_neg hR.le] at h2
    have h3 : R ^ alphaExp ε ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    rwa [mul_right_comm, inv_mul_cancel₀ h3, one_mul] at h2
  refine ⟨h1, fun n => ⟨(Scaled.prefactor ε g lam n R)⁻¹, ?_, ?_, fun x => ?_⟩⟩
  · exact inv_nonneg.2 (div_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg hχ.le _))
  · rw [Scaled.prefactor, inv_div, div_eq_mul_inv, ← Real.rpow_neg hR.le]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hχ.le h1 (2 * n)) (Real.rpow_nonneg hR.le _)).trans_eq ?_
    rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast hR.le, ← Real.rpow_add hR]
    congr 2
    unfold Scaled.exponent
    push_cast
    ring
  · have h2 : Scaled.prefactor ε g lam n R ≠ 0 := (div_pos (Real.rpow_pos_of_pos hR _) (pow_pos hχ _)).ne'
    rw [Scaled.weight_fin, inv_mul_cancel_left₀ h2]

/-- The first bound in (e.src.tree). -/
private theorem exists_first (h1 : 1 ≤ r₁) : ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, Run r₁ ε g lam R₁ → ∀ R ∈ Set.Icc r₁ R₁,
    (Summable fun x : Site => Real.exp (b / 3 * siteNorm x / R) * twoPoint (cutLaw ε g lam R 0) x) ∧
      ∑' x : Site, Real.exp (b / 3 * siteNorm x / R) * twoPoint (cutLaw ε g lam R 0) x ≤ C * R ^ alphaExp ε := by
  obtain ⟨b₀, hb₀, -, h⟩ := exists_profile_tilt h1
  obtain ⟨X, hX, hpre⟩ := exists_prefactor
  refine ⟨b₀, hb₀, 7 * X, by positivity, fun b hb hbb {ε g lam R₁} hh R hR => ?_⟩
  obtain ⟨hR1, -, hs, -⟩ := hh.at h1 hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hP0 := hs.profile.1
  have h2 (k : Fin 3) := summable_cosh (w := profileWeight ε g lam R) (s := fun x : Site => b * (x k : ℝ) / R) (A := 21 / 20) hP0 fun N => by
    have h3 := h b hb hbb hh R hR N k
    have h4 := Present.summable_of_ofReal (f := fun x : Site => profileWeight ε g lam R x * coshN N (b * (x k : ℝ) / R)) (fun x => mul_nonneg (hP0 x) (coshN_nonneg _ _))
      (A := ENNReal.ofReal (21 / 20)) ENNReal.ofReal_ne_top (by
        refine le_of_eq_of_le (tsum_congr fun x => ?_) h3
        rw [ENNReal.ofReal_mul (hP0 x), div_mul_eq_mul_div])
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h4
  obtain ⟨h5, h6⟩ := summable_directions hP0 (fun x => (Real.exp_pos _).le) (fun x => exp_norm_le hb.le hR0 x) h2
  have h7 (x : Site) : Real.exp (b / 3 * siteNorm x / R) * twoPoint (cutLaw ε g lam R 0) x = cutChi ε g lam R * (Real.exp (b / 3 * siteNorm x / R) * profileWeight ε g lam R x) := by
    rw [profileWeight, mul_left_comm, mul_div_cancel₀ _ hs.chi_pos.ne']
  simp only [h7, tsum_mul_left]
  refine ⟨h5.mul_left _, ?_⟩
  have h8 := (hpre hh.param hR0 hs.chi_pos (hh.strip R hR).2).1
  rw [Fintype.card_fin] at h6
  calc _ ≤ X * R ^ alphaExp ε * 7 := mul_le_mul h8 (h6.trans (by norm_num)) (tsum_nonneg fun x => mul_nonneg (Real.exp_pos _).le (hP0 x)) (hs.chi_pos.le.trans h8)
    _ = _ := by ring

/-- The second bound in (e.src.tree). -/
private theorem exists_second (h1 : 1 ≤ r₁) : ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, Run r₁ ε g lam R₁ → ∀ R ∈ Set.Icc r₁ R₁,
    (Summable fun x : PinnedFamily Site (2 * 2) => Real.exp (b / 3 * siteDiam x.1 / R) * signedCumulant (cutLaw ε g lam R 0) x.1) ∧
      ∑' x : PinnedFamily Site (2 * 2), Real.exp (b / 3 * siteDiam x.1 / R) * signedCumulant (cutLaw ε g lam R 0) x.1 ≤ C * runningCoupling ε g lam R * R ^ (3 + 2 * alphaExp ε) := by
  obtain ⟨b₀, hb₀, C, hC, h⟩ := exists_quartic_tilt h1
  obtain ⟨X, hX, hpre⟩ := exists_prefactor
  refine ⟨b₀, hb₀, X ^ (2 * 2) * (96 * C), by positivity, fun b hb hbb {ε g lam R₁} hh R hR => ?_⟩
  obtain ⟨hR1, -, hs, -⟩ := hh.at h1 hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hw : ∀ x : PinnedFamily Site (2 * 2), 0 ≤ shapeWeight ε g lam R x.1 := fun x => Present.shapeWeight_nonneg (n := 2) hh.param hR0 (by norm_num) (by simp) x.1
  have h2 (a : Fin (2 * 2) × Fin (2 * 2) × Fin 3) := summable_cosh (w := fun x : PinnedFamily Site (2 * 2) => shapeWeight ε g lam R x.1)
    (s := fun x => b * ((x.1 a.1 a.2.2 : ℝ) - x.1 a.2.1 a.2.2) / R) hw fun N => h b hb hbb hh R hR N a.2.2 a.1 a.2.1
  have hne : Nonempty (Fin (2 * 2)) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨h5, h6⟩ := summable_directions hw (fun x => (Real.exp_pos _).le) (fun x => exp_diam_le hb.le hR0 x.1) h2
  obtain ⟨p, hp0, hp, hV⟩ := (hpre hh.param hR0 hs.chi_pos (hh.strip R hR).2).2 2
  have h7 (x : PinnedFamily Site (2 * 2)) : Real.exp (b / 3 * siteDiam x.1 / R) * signedCumulant (cutLaw ε g lam R 0) x.1 = p * (Real.exp (b / 3 * siteDiam x.1 / R) * shapeWeight ε g lam R x.1) := by
    rw [hV, mul_left_comm]
  simp only [h7, tsum_mul_left]
  refine ⟨h5.mul_left _, ?_⟩
  have hexp : alphaExp ε + (((2 : ℕ) : ℝ) - 1) * (3 + alphaExp ε) = 3 + 2 * alphaExp ε := by push_cast; ring
  rw [hexp] at hp
  have h8 : 2 * ((Fintype.card (Fin (2 * 2) × Fin (2 * 2) × Fin 3) : ℝ) * (C * runningCoupling ε g lam R)) = 96 * C * runningCoupling ε g lam R := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    norm_num
    ring
  rw [h8] at h6
  refine (mul_le_mul hp h6 (tsum_nonneg fun x => mul_nonneg (Real.exp_pos _).le (hw x)) (hp0.trans hp)).trans_eq ?_
  ring

/-- The configurations of two points. -/
private theorem pinnedPair_bijective : Function.Bijective FlowSeries.pinnedPair := by
  refine ⟨FlowSeries.pinnedPair_injective, fun x => ⟨x.1 ⟨1, by norm_num⟩, Subtype.ext (funext fun i => ?_)⟩⟩
  rw [FlowSeries.pinnedPair_val]
  have h0 : x.1 ⟨0, by norm_num⟩ = 0 := x.2 _ rfl
  match i with
  | ⟨0, _⟩ => exact h0.symm
  | ⟨1, _⟩ => rfl

private theorem siteDiam_pinnedPair_le (z : Site) : siteDiam (FlowSeries.pinnedPair z).1 ≤ siteNorm z := by
  have hne : Nonempty (Fin (2 * 1)) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨i, j, h⟩ := exists_siteDiam_le (FlowSeries.pinnedPair z).1
  refine h.trans ?_
  have hz : siteNorm (0 : Site) = 0 := by rw [siteNorm, show siteToSpace 0 = 0 by ext; simp [siteToSpace], norm_zero]
  have h0 := Present.siteNorm_nonneg z
  rw [FlowSeries.pinnedPair_val]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => change siteNorm (0 - 0) ≤ _; rwa [sub_zero, hz]
  | ⟨0, _⟩, ⟨1, _⟩ => change siteNorm (0 - z) ≤ _; rw [zero_sub, Present.siteNorm_neg]
  | ⟨1, _⟩, ⟨0, _⟩ => change siteNorm (z - 0) ≤ _; rw [sub_zero]
  | ⟨1, _⟩, ⟨1, _⟩ => change siteNorm (z - z) ≤ _; rwa [sub_self, hz]

/-- (e.src.moments) for `n = 1`, from the exponential moment. -/
private theorem moments_one (hp : IsFlowParam ε g lam) (hR : 0 < R) {c A : ℝ} (hc : 0 < c) (h : (Summable fun x : Site => Real.exp (c * siteNorm x / R) * twoPoint (cutLaw ε g lam R 0) x) ∧
      ∑' x : Site, Real.exp (c * siteNorm x / R) * twoPoint (cutLaw ε g lam R 0) x ≤ A) (k : ℕ) :
    (Summable fun x : PinnedFamily Site (2 * 1) => (1 + siteDiam x.1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) x.1) ∧
      ∑' x : PinnedFamily Site (2 * 1), (1 + siteDiam x.1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) x.1 ≤ k.factorial / c ^ k * Real.exp c * A := by
  let e := Equiv.ofBijective _ pinnedPair_bijective
  have hG0 (x : Site) := FlowRunning.twoPoint_nonneg hp hR x
  have hV (x : Site) : signedCumulant (cutLaw ε g lam R 0) (FlowSeries.pinnedPair x).1 = twoPoint (cutLaw ε g lam R 0) x := by
    have h' := (FlowRunning.cumulant_pair hp hR (FlowSeries.pinnedPair x).1).trans
      (FlowRunning.pairMoment_cut hp hR ((FlowSeries.pinnedPair x).1 0) ((FlowSeries.pinnedPair x).1 1))
    change _ = twoPoint _ (x - 0) at h'
    rwa [sub_zero] at h'
  have h1 (z : Site) : (1 + siteDiam (FlowSeries.pinnedPair z).1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) (FlowSeries.pinnedPair z).1 ≤
      k.factorial / c ^ k * Real.exp c * (Real.exp (c * siteNorm z / R) * twoPoint (cutLaw ε g lam R 0) z) := by
    rw [hV, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hG0 z)
    have h2 : 0 ≤ siteDiam (FlowSeries.pinnedPair z).1 / R := div_nonneg (siteDiam_nonneg _) hR.le
    have h3 := div_le_div_of_nonneg_right (siteDiam_pinnedPair_le z) hR.le
    refine (pow_le_pow_left₀ (by positivity) (add_le_add_right h3 1) k).trans ((Present.pow_le_exp hc (by linarith) k).trans_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h2 := h.1.mul_left (k.factorial / c ^ k * Real.exp c)
  have h3 : Summable fun z : Site => (1 + siteDiam (FlowSeries.pinnedPair z).1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) (FlowSeries.pinnedPair z).1 :=
    h2.of_nonneg_of_le (fun z => mul_nonneg (pow_nonneg (add_nonneg zero_le_one (div_nonneg (siteDiam_nonneg _) hR.le)) k) (by rw [hV]; exact hG0 z)) h1
  refine ⟨e.summable_iff.1 h3, ?_⟩
  rw [← e.tsum_eq]
  refine (Summable.tsum_le_tsum h1 h3 h2).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)

/-- (e.src.moments) for `n ≥ 2`, from (e.flow.moments). -/
private theorem moments_shape (hp : IsFlowParam ε g lam) (hR : 0 < R) (hg : 0 ≤ runningCoupling ε g lam R) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {A p : ℝ} (hp0 : 0 ≤ p)
    (hV : ∀ x : Fin (2 * n) → Site, signedCumulant (cutLaw ε g lam R 0) x = p * shapeWeight ε g lam R x)
    (h : ∫⁻ z, ENNReal.ofReal (1 + pairDistSum k z) ∂runningShape ε g lam R n ≤ ENNReal.ofReal (A * runningCoupling ε g lam R ^ (n - 1))) :
    (Summable fun x : PinnedFamily Site (2 * n) => (1 + siteDiam x.1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) x.1) ∧
      ∑' x : PinnedFamily Site (2 * n), (1 + siteDiam x.1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) x.1 ≤ p * (2 ^ k * (|A| * runningCoupling ε g lam R ^ (n - 1))) := by
  have hne : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have hw (x : PinnedFamily Site (2 * n)) : 0 ≤ shapeWeight ε g lam R x.1 := Present.shapeWeight_nonneg (n := n) hp hR (by omega) (by simp) x.1
  have hB : 0 ≤ |A| * runningCoupling ε g lam R ^ (n - 1) := by positivity
  have hd0 (x : PinnedFamily Site (2 * n)) : 0 ≤ (1 + siteDiam x.1 / R) ^ k := pow_nonneg (add_nonneg zero_le_one (div_nonneg (siteDiam_nonneg _) hR.le)) k
  rw [lintegral_runningShape] at h
  have h1 : ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal ((1 + siteDiam x.1 / R) ^ k * shapeWeight ε g lam R x.1) ≤ ENNReal.ofReal (2 ^ k * (|A| * runningCoupling ε g lam R ^ (n - 1))) := by
    have h2 (x : PinnedFamily Site (2 * n)) : ENNReal.ofReal ((1 + siteDiam x.1 / R) ^ k * shapeWeight ε g lam R x.1) ≤
        ENNReal.ofReal (2 ^ k) * (ENNReal.ofReal (shapeWeight ε g lam R x.1) * ENNReal.ofReal (1 + pairDistSum k fun i => scaledSite R (x.1 i))) := by
      rw [← ENNReal.ofReal_mul (hw x), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (one_add_diam_pow_le hR x.1 k) (hw x)).trans_eq ?_)
      ring
    refine (ENNReal.tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg hg _))))
  obtain ⟨h3, h4⟩ := Present.summable_of_ofReal (fun x => mul_nonneg (hd0 x) (hw x)) ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by positivity)] at h4
  have h5 (x : PinnedFamily Site (2 * n)) : (1 + siteDiam x.1 / R) ^ k * signedCumulant (cutLaw ε g lam R 0) x.1 = p * ((1 + siteDiam x.1 / R) ^ k * shapeWeight ε g lam R x.1) := by
    rw [hV, mul_left_comm]
  simp only [h5, tsum_mul_left]
  exact ⟨h3.mul_left p, mul_le_mul_of_nonneg_left h4 hp0⟩

end ZeroSource

open ZeroSource

/-- **Proposition 9.1, Decay at zero source** (`p.src.tree`, line 2733). -/
public theorem decayAtZeroSource : Phi44Eps.DecayAtZeroSource.Stmt := by
  filter_upwards [weakRegionTheorem] with Cw hCw
  obtain ⟨r₁, ⟨Ck, Cnk, C₀, hweak⟩, h1⟩ := (hCw.and (eventually_ge_atTop 1)).exists
  obtain ⟨b₁, hb₁, C₁, hC₁, hfirst⟩ := exists_first h1
  obtain ⟨b₂, hb₂, C₂, hC₂, hsecond⟩ := exists_second h1
  obtain ⟨X, hX, hpre⟩ := exists_prefactor
  have hb : 0 < min b₁ b₂ := lt_min hb₁ hb₂
  set b := min b₁ b₂ with hbdef
  have hc : 0 < b / 3 := by positivity
  refine ⟨b / 3, hc, C₁ + C₂, fun n k => if n = 1 then k.factorial / (b / 3) ^ k * Real.exp (b / 3) * C₁ else X ^ (2 * n) * (2 ^ k * |Cnk n k|), ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)] with δ hδ
  filter_upwards [hweak δ hδ.1 hδ.2] with gw h2
  filter_upwards [h2] with Rstar h3
  obtain ⟨hr, _, _, εstar, hε, h4⟩ := h3
  refine ⟨min εstar (1 / 10), by positivity, fun ε hε0 hε1 g lam hg R hR hw => ?_⟩
  have hp : IsFlowParam ε g lam := ⟨hε0, (hε1.trans_le (min_le_right _ _)).le, hg⟩
  obtain ⟨-, hmom, -, -, hstrip, hloop⟩ := h4 ε hε0 (hε1.trans_le (min_le_left _ _)) g lam hg R hR hw.inStrip
  have hr0 : 0 < r₁ := one_pos.trans_le h1
  have hrun : Run r₁ ε g lam R := ⟨hp, hstrip, fun t ht => (hloop t ht).1, fun t ht => by
    have h5 := (runningEquations ε g lam t hp (hr0.trans_le ht.1) (hstrip t ht).1).2.2.2.1
    linarith [(hloop t ht).2]⟩
  have hmem : R ∈ Set.Icc r₁ R := ⟨hr.trans hR, le_rfl⟩
  have hR0 : 0 < R := hr0.trans_le hmem.1
  have hs := (hrun.at h1 hmem).2.2.1
  have hg0 := hs.coupling_pos
  have hf := hfirst b hb (min_le_left _ _) hrun R hmem
  have hq := hsecond b hb (min_le_right _ _) hrun R hmem
  refine ⟨⟨hf.1, hf.2.trans ?_⟩, ⟨hq.1, hq.2.trans ?_⟩, fun n k hn => ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) (Real.rpow_nonneg hR0.le _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) hg0.le) (Real.rpow_nonneg hR0.le _)
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · obtain ⟨h5, h6⟩ := moments_one hp hR0 hc hf k
      refine ⟨h5, h6.trans_eq ?_⟩
      simp only [ite_true, Nat.sub_self, pow_zero, Nat.cast_one, sub_self, zero_mul, add_zero, mul_one]
      ring
    · obtain ⟨p, hp0, hple, hV⟩ := (hpre hp hR0 hs.chi_pos (hstrip R hmem).2).2 n
      obtain ⟨h5, h6⟩ := moments_shape hp hR0 hg0.le hn2 k hp0 hV ((hmom R ⟨hR, le_rfl⟩).2 n k hn2)
      refine ⟨h5, h6.trans ?_⟩
      rw [ite_eq_right (by omega)]
      refine (mul_le_mul_of_nonneg_right hple (by positivity)).trans_eq ?_
      ring

end Phi44Eps.Proofs
