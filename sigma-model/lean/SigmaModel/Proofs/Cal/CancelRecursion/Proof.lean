module

public import SigmaModel.Proofs.Cal.CancelRecursion.Recursion
import SigmaModel.Proofs.Stiff.BufferGeometry.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `CalCancelRecursion`, P2:L4889–4902
The pinned initial smoothing and the cutoff recursion. The thresholds are chosen here: the
residual support fixes `L`, `τ` and `σ`; the buffer geometry fixes the height `H`; and the strength
`b` is taken large so that the patch of radius `⌈Dpatch log(2+b)⌉` fits in every level up to the
end of the lag and the accuracy `b^(-1/4)` is inside the chart.
-/

public section

open Filter Topology

namespace SigmaModel

open Compact Stiff Cal CalCancelRecursion HistoryRegularIntegral

/-- The conditions on the strength, for a patch multiplier at least `1`. -/
private theorem CalCancelRecursion.large_strength {Dpatch Dlag CL ε₀ : ℝ} (hD : 1 ≤ Dpatch) (hDlag : 0 < Dlag)
    (hCL : 0 < CL) (hε₀ : 0 < ε₀) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b, b₀ ≤ b →
      0 < b ^ (-(1/4 : ℝ)) ∧ b ^ (-(1/4 : ℝ)) ≤ ε₀ ∧ 20 ≤ ⌈Dpatch * logScale b⌉₊ ∧
      CL * ((⌈Dlag * logScale b + logScale b ^ 2⌉₊ : ℕ) : ℝ) ≤ b / 2 ∧
      4 * (⌈Dpatch * logScale b⌉₊ : ℝ) ≤ (1 + Real.log b) ^ 2 := by
  have hshift : Tendsto (fun b : ℝ => 2 + b) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have h1 : ∀ᶠ b : ℝ in atTop, b ^ (-(1/4 : ℝ)) ≤ ε₀ :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).eventually (eventually_le_nhds hε₀)
  have h2 : ∀ᶠ b : ℝ in atTop, max 20 (4 * (Dpatch + 1)) ≤ logScale b :=
    (Real.tendsto_log_atTop.comp hshift).eventually_ge_atTop _
  have h3 : Tendsto (fun b : ℝ => logScale b ^ 2 / b) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 2 one_ne_zero).comp hshift
    refine h.congr fun b => ?_
    simp only [Function.comp_apply, logScale]
    ring_nf
  have hsmall : 0 < 1 / (2 * CL * (Dlag + 2)) := by positivity
  have h4 := h3.eventually (eventually_le_nhds hsmall)
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (h1.and (h2.and h4))
  refine ⟨max b₀ 2, le_trans one_le_two (le_max_right _ _), fun b hb => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hb₀ b ((le_max_left _ _).trans hb)
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  have hb0 : 0 < b := by linarith
  set L := logScale b with hL
  have hL20 : 20 ≤ L := (le_max_left _ _).trans e2
  have hLD : 4 * (Dpatch + 1) ≤ L := (le_max_right _ _).trans e2
  have hDL : 0 ≤ Dpatch * L := by nlinarith
  have hm1 := Nat.le_ceil (Dpatch * L)
  have hm2 := Nat.ceil_lt_add_one hDL
  have hh := Nat.ceil_lt_add_one (show 0 ≤ Dlag * L + L ^ 2 by nlinarith)
  refine ⟨Real.rpow_pos_of_pos hb0 _, e1, ?_, ?_, ?_⟩
  · have : (20 : ℝ) ≤ (⌈Dpatch * L⌉₊ : ℝ) := by nlinarith
    exact_mod_cast this
  · have h5 : Dlag * L + L ^ 2 + 1 ≤ (Dlag + 2) * L ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (show L ≤ L ^ 2 by nlinarith) hDlag.le]
    rw [div_le_iff₀ hb0] at e3
    have h6 : CL * ((Dlag + 2) * L ^ 2) ≤ b / 2 := by
      have h7 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ CL * (Dlag + 2) by positivity)
      have h8 : CL * (Dlag + 2) * (1 / (2 * CL * (Dlag + 2)) * b) = b / 2 := by
        field_simp
      rw [h8] at h7
      linarith
    exact (mul_le_mul_of_nonneg_left (hh.le.trans h5) hCL.le).trans h6
  · have h5 : L ≤ 1 + Real.log b := by
      have h6 : Real.log (2 + b) ≤ Real.log (2 * b) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul two_ne_zero hb0.ne'] at h6
      have h7 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      rw [hL, logScale]
      linarith
    have h8 : 4 * (⌈Dpatch * L⌉₊ : ℝ) ≤ L ^ 2 := by nlinarith
    exact h8.trans (pow_le_pow_left₀ (by linarith) h5 2)

/-- Every level up to the end of the lag holds the patch, P2:L4896. -/
private theorem CalCancelRecursion.levels_fit {s : Schedule} (hs : s.Valid) {D : Chain s hs} {r : Rules}
    (hC : r.ChainInput D) (hCL : 0 < r.CL) {H₁ : ℝ} (hH : H₁ ≤ s.H) (hD₀ : r.C₁ + 2 ≤ s.H)
    (hbuf : ∀ s : Schedule, s.n = r.n → s.L = r.L → s.mesh = r.t.mesh → H₁ ≤ s.H → 0 ≤ s.D₀ →
      s.D₀ ≤ s.H → r.a * rBeta r.n s.β ≤ s.R → s.Valid → ∀ i < s.J, ∀ b : ℝ, 1 ≤ b →
        b ≤ 2 * r.CL * (s.H + (s.J - i : ℕ)) →
        1 * (1 + Real.log b) ^ 2 ≤ s.sideAt false (i+1) ∧
        4 * s.sideAt false (i+1) ≤ s.sideAt true (i+1))
    (i₀ i₁ : Fin (s.J+1)) (h01 : i₀ < i₁) {m h : ℕ} (h1 : 1 ≤ D.b i₀.val)
    (hlag : i₁.val - i₀.val ≤ h) (hCh : r.CL * h ≤ D.b i₀.val / 2)
    (hm : 4 * (m : ℝ) ≤ (1 + Real.log (D.b i₀.val)) ^ 2)
    (k : Fin (s.J+1)) (hk : k ≤ i₁) : 4 * m ≤ s.sideAt true k := by
  obtain ⟨hsn, hsL, hmesh, hsD, haR, -, -, -, -, hclock, -⟩ := hC
  have hb := (hclock.2.2.2.2.1 i₀.val (Nat.le_of_lt_succ i₀.isLt)).2.2
  have h01' : i₀.val < i₁.val := h01
  have hi₁ : i₁.val ≤ s.J := Nat.le_of_lt_succ i₁.isLt
  have hsplit : ((s.J - i₀.val : ℕ) : ℝ) ≤ (s.J - (i₁.val - 1) : ℕ) + h := by
    exact_mod_cast show s.J - i₀.val ≤ (s.J - (i₁.val - 1)) + h by omega
  have hb2 : D.b i₀.val ≤ 2 * r.CL * (s.H + (s.J - (i₁.val - 1) : ℕ)) := by
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_left hsplit s.H) hCL.le
    have h3 : r.CL * (s.H + (s.J - i₀.val : ℕ)) ≤
        r.CL * (s.H + (s.J - (i₁.val - 1) : ℕ)) + r.CL * h := by
      rw [← mul_add, add_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hCL.le
    linarith
  have h4 := hbuf s hsn hsL hmesh hH hs.2.2.2.2.2.2.1 (hsD ▸ hD₀) (hsn ▸ haR) hs
    (i₁.val - 1) (by omega) (D.b i₀.val) h1 hb2
  rw [show i₁.val - 1 + 1 = i₁.val by omega, one_mul] at h4
  have h5 : 4 * m ≤ s.sideAt false i₁.val := by
    exact_mod_cast hm.trans h4.1
  have h6 : s.sideAt true i₁.val ≤ s.sideAt true k.val := by
    simp only [Schedule.sideAt, referenceSide, ite_true]
    have hk' : k.val ≤ i₁.val := hk
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by
      have := hs.2.1
      omega) (by omega))
  omega

theorem CalCancelRecursion.proof : CalCancelRecursion.Stmt := by
  intro k hn hφ hh hcsp hη hα hA hE hcK hc hB haPred h8 hcK' hα' hα''
  obtain ⟨L₀, hL₀, hsupport⟩ := support_general hB haPred
  refine ⟨L₀, by omega, fun L hL hdy core hstar hcoreL hNoise kpen ζ hN hk hζ hζ1 => ?_⟩
  simp only [RuleCore.starred, Prod.mk.injEq] at hstar
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hcB, hcaPred⟩ := hstar
  have hthr : ∃ τ₀ > 0, ∀ τ, 0 < τ → τ ≤ τ₀ → ∃ σ₀ > 0, ∀ r : Rules, r.toRuleCore = core →
      r.Valid → r.t.τ = τ → r.t.σ ≤ σ₀ → Real.sqrt r.t.δ ≤ τ^3 →
      Real.sqrt (r.t.kpen * r.t.δ) ≤ r.t.σ/8 →
      ∃ τ₁ σ₁ : ℝ, ConditionalRadii r.t τ₁ σ₁ ∧
        ∀ {g : Grid} {n : ℕ}, 1 ≤ n → ∀ {j : ℕ} {c b : ℝ} {φ : ℝ → ℝ} {t : Tests}
          {I : Incoming g n} {S Sstar : Config g.Y n → Config g.X n} {Ader : ℕ → ℝ},
          g.L = r.L → g.Legal → IsBump φ → t.Valid → I.K.transpose = I.K →
          (∀ f : g.X → ℝ, c * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤
            quadratic (g.A φ I.K) f) →
          0 ≤ c →
          (∀ x, ∑ y, |g.A φ I.K x y| * (siteDist x y : ℝ)^2 *
            Real.exp (r.aPred * siteDist x y / g.L) ≤ r.B) →
          g.A φ I.K * g.P φ I.K = (g.Q φ).transpose →
          (∀ x, ∑ Y, g.P φ I.K x Y = 1) → g.PredictionBound φ I.K r.aPred r.B →
          CompactCentreEstimates g φ I b t.τ t.kpen t.δ t.σ r.Cc r.ac Ader j Sstar S →
          ConditionalRadii t τ₁ σ₁ →
          ∀ V ∈ chart (2 * t.τ), ∀ q : Config g.X n,
            (∀ x, residualChord q (S V) x ≤ 2 * t.σ) →
              q ∈ chart (t.τ / 2) ∧ ∀ Y, 1 / 2 < ‖g.mean φ q Y‖ := by
    by_cases hpos : 0 < core.Cc ∧ 0 < core.ac
    · obtain ⟨τ₀, σ₀, hτ₀, hσ₀, h⟩ := hsupport L hL hpos.1 hpos.2
      refine ⟨τ₀, hτ₀, fun τ hτ hττ => ⟨σ₀ * τ, mul_pos hσ₀ hτ, ?_⟩⟩
      intro r hr hv htau hσ hδ hkd
      have hB' : r.B = k.B := (congrArg RuleCore.B hr).trans hcB
      have ha' : r.aPred = k.aPred := (congrArg RuleCore.aPred hr).trans hcaPred
      have hL' : r.L = L := (congrArg RuleCore.L hr).trans hcoreL
      have hCc : r.Cc = core.Cc := congrArg RuleCore.Cc hr
      have hac : r.ac = core.ac := congrArg RuleCore.ac hr
      have hvt : r.t.Valid := by
        unfold Rules.Valid at hv
        exact hv.2.2.2.2.1
      refine ⟨τ₀, σ₀, ⟨htau ▸ hτ, htau ▸ hττ, sigma_pos hvt, htau ▸ hσ, htau ▸ hδ, hkd⟩, ?_⟩
      rw [hB', ha', hCc, hac, hL']
      exact h
    · refine ⟨1, one_pos, fun τ _ _ => ⟨1, one_pos, fun r hr hv _ _ _ _ => ?_⟩⟩
      unfold Rules.Valid at hv
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        hCc, hac, -⟩ := hv
      rw [show r.Cc = core.Cc from congrArg RuleCore.Cc hr] at hCc
      rw [show r.ac = core.ac from congrArg RuleCore.ac hr] at hac
      exact absurd ⟨hCc, hac⟩ hpos
  obtain ⟨τ₀, hτ₀, hthr⟩ := hthr
  refine ⟨τ₀, hτ₀, fun τ hτ hττ => ?_⟩
  obtain ⟨σ₀, hσ₀, hthr⟩ := hthr τ hτ hττ
  refine ⟨σ₀, hσ₀, fun r hr hv _ _ _ htau hσ hδ hkd => ?_⟩
  obtain ⟨τ₁, σ₁, hrad, hsupp⟩ := hthr r hr hv htau hσ hδ hkd
  have hv' := hv
  unfold Rules.Valid at hv'
  obtain ⟨hn3, hL10, hdyr, -, ht, -, -, -, -, -, ha, ha₂, hmesh, -, hCL, -, -, -, -, -, -, -, -,
    -, -, -, -, hC₁, -⟩ := hv'
  have hτr : 0 < r.t.τ := htau ▸ hτ
  obtain ⟨H₁, hH₁, hbuf⟩ := CompactBufferGeometry.proof r.n r.L hn3 (by omega) hdyr
    r.a (2 * r.CL) 1 1 ha (by positivity) one_pos one_pos r.t.mesh 2 (by omega)
  refine ⟨max H₁ (r.C₁ + 2), hH₁.trans (le_max_left _ _), ?_⟩
  intro l B C c P hBpos hCpos hcpos χ Dlag hDlag
  refine ⟨1, one_pos, fun Dpatch hDpatch => ?_⟩
  have hε₀ : 0 < min (r.t.τ / 4) (2 * r.a₂ / r.t.mesh) := by
    have h1 : (0 : ℝ) < r.t.mesh := by exact_mod_cast (show 0 < r.t.mesh by omega)
    have h2 : 0 < r.a₂ := by linarith
    exact lt_min (by linarith) (by positivity)
  obtain ⟨b₀, hb₀, hlarge⟩ := large_strength hDpatch hDlag hCL hε₀
  refine ⟨b₀, hb₀, ?_⟩
  intro s hs D hH E hEv i₀ i₁ h01 b m ε hb hlag mode child F hprop hbounds
  have hC : r.ChainInput D := hEv.1
  obtain ⟨e1, e2, e3, e4, e5⟩ := hlarge b hb
  have hfit : ∀ j : Fin (s.J+1), j ≤ i₁ → 4 * m ≤ s.sideAt true j := by
    refine levels_fit hs hC hCL ((le_max_left _ _).trans hH) ((le_max_right _ _).trans hH)
      (fun s h1 h2 h3 h4 h5 h6 h7 h8 i hi b hb1 hb2 => ?_) i₀ i₁ h01 (hb₀.trans hb) hlag e4 e5
    have h := hbuf s h1 h2 h3 h4 h5 h6 h7 h8 i hi b hb1 hb2
    exact ⟨h.1, h.2.1⟩
  have hlev := fun i : Fin s.J => exists_level hv hsupp hrad (D := D) hC i
  choose A hA using hlev
  have hmesheq : s.mesh = r.t.mesh := hC.2.2.1
  have hε₁ : ε ≤ r.t.τ / 4 := e2.trans (min_le_left _ _)
  let S : Setting D r m ε B i₀ i₁ :=
    { A := A
      good := fun i => (hA i).1
      eqs := fun i => (hA i).2
      valid := hv
      input := hC
      twenty := e3
      three := fun j => hs.2.2.2.2.2.2.2.2.1 true j (Nat.le_of_lt_succ j.isLt)
      fit := fun j _ h => hfit j h
      eps_pos := e1
      eps_chart := by linarith
      eps_mesh := by
        rw [hmesheq]
        exact e2.trans (min_le_right _ _)
      bound := hBpos.le }
  exact ⟨smooth S χ mode child F, smooth_geometry, smooth_recursive hprop hbounds h01,
    smooth_regular hprop hbounds h01⟩

end SigmaModel
