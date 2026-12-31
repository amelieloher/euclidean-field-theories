module

public import SigmaModel.Statements.Stiff.Prediction
import SigmaModel.Proofs.Stiff.Prediction.Free
import SigmaModel.Proofs.Stiff.Prediction.Grid
import SigmaModel.Proofs.Pred.Prediction.Closed.CutGridPrediction
import SigmaModel.Proofs.Pred.ReferenceForm.Reference
import SigmaModel.Proofs.Pred.ReferenceForm.FoldDecay
import SigmaModel.Proofs.Compact.GridFacts.Weights
import Mathlib.Tactic.Ring

/-!
# `UniformPrediction.Stmt`: l.clk.pred with constants before the width

P2:L2345–2350, L2363–2379, L2400–2408. `CutGridPrediction` is applied at the fixed width
`F.rate / 8` to the free kernel `κ₀` and `K₀ = fold κ₀ + (K - fold κ)`. The change
`K - K₀ = fold (κ - κ₀)` is of size `C_L / b` and is removed by a perturbation of the inverse
for `b` large.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.PredReference
open scoped Matrix Topology

namespace SigmaModel.UniformPrediction

private theorem eventually_small (k : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), k * δ ≤ e := by
  have h : Filter.Tendsto (fun δ : ℝ => k * δ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_id).tendsto (0 : ℝ) (f := fun δ => k * δ)
  exact h.eventually (eventually_le_nhds he)

private theorem strip_entry {R : ℕ} [NeZero R] {L : ℕ} {α A E rate : ℝ}
    {K Kbar : Matrix (Site R R) (Site R R) ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h : StripBound L α A E rate K Kbar) (x y : Site R R) :
    |(K - Kbar) x y| ≤ A * (1 + E) / L * Real.exp (-rate * siteDist x y) := by
  have hexp (t : ℝ) (ht : 0 ≤ t) : Real.exp (-α * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hw : stripWeight L α E x ≤ 1 + E := by
    unfold stripWeight
    rw [mul_div_assoc]
    exact add_le_add (hexp _ (by positivity))
      (mul_le_of_le_one_right hE (hexp _ (Nat.cast_nonneg _)))
  refine (h x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  exact (mul_le_mul_of_nonneg_left hw (div_nonneg hA (Nat.cast_nonneg _))).trans_eq
    (by ring)

/-- The smallness of the change of kernel needed on one torus. -/
private structure Small (c₁ h r D M Cf : ℝ) (L : ℕ) (δ : ℝ) : Prop where
  form : M * δ ≤ c₁ / 2
  entry : Cf * δ ≤ 1
  moment : Cf * momentConst (h / 2) * δ ≤ 1
  half : rowConst r D L * Cf * (2 * (1 + 2 / (h / 2))) ^ 2 * δ ≤ 1 / 2
  inv : 2 * rowConst r D L ^ 2 * Cf * (2 * (1 + 2 / (h / 2))) ^ 2 * δ ≤ 1 / L

private theorem eventually_Small {c₁ : ℝ} (hc₁ : 0 < c₁) (h r D M Cf : ℝ)
    {L : ℕ} (hL : 0 < L) : ∀ᶠ δ in 𝓝 (0 : ℝ), Small c₁ h r D M Cf L δ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  filter_upwards [eventually_small M (half_pos hc₁), eventually_small Cf one_pos,
    eventually_small (Cf * momentConst (h / 2)) one_pos,
    eventually_small (rowConst r D L * Cf * (2 * (1 + 2 / (h / 2))) ^ 2)
      (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_small (2 * rowConst r D L ^ 2 * Cf * (2 * (1 + 2 / (h / 2))) ^ 2)
      (show (0 : ℝ) < 1 / L by positivity)] with δ h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

end SigmaModel.UniformPrediction

namespace SigmaModel

open UniformPrediction

theorem UniformPrediction.proof : UniformPrediction.Stmt := by
  intro φ hφ F
  have hFr := F.rate_pos
  obtain ⟨c₀, B₀, hc₀, hB₀, hfree⟩ := free_planeForm F
  obtain ⟨c₁, B₁, _, _, r, D, hc₁, hB₁, _, _, hr, hD, hcut⟩ :=
    CutGridPrediction.proof φ hφ c₀ B₀ (F.rate / 8) hc₀ hB₀ (by positivity)
  obtain ⟨a, ha, har, haF⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ r / 2 ∧ a ≤ F.rate / 64 :=
    ⟨min (r / 2) (F.rate / 64), lt_min (by positivity) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨Bq, hBq, hQ⟩ := CompactGridFacts.Q_uniform hφ
  obtain ⟨Cz, hCz, hfold₀⟩ := fold_entry_decay (rate := F.rate / 8 / 2) (by positivity)
  have hr₀ : 0 < F.rate / 8 / 2 := by positivity
  have hM₀ : 0 < Cz * B₀ * momentConst (F.rate / 8 / 2) :=
    mul_pos (mul_pos hCz hB₀) (momentConst_pos hr₀)
  obtain ⟨B, hB, hBB, hBP, hBC, hBM⟩ : ∃ B : ℝ, 0 < B ∧ B₁ + 1 ≤ B ∧
      D + 3 * Real.exp (3 * a) ≤ B ∧ D + 1 ≤ B ∧
      Cz * B₀ * momentConst (F.rate / 8 / 2) + 1 + 1 + 4 * Bq * Real.exp (2 * a) ≤ B := by
    have h1 : 0 < 4 * Bq * Real.exp (2 * a) := by positivity
    have h2 : 0 < Real.exp (3 * a) := Real.exp_pos _
    refine ⟨(B₁ + 1) + (D + 3 * Real.exp (3 * a)) + (D + 1) +
      (Cz * B₀ * momentConst (F.rate / 8 / 2) + 1 + 1 + 4 * Bq * Real.exp (2 * a)),
      ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨c₁ / 2, B, a, half_pos hc₁, hB, ha, ?_⟩
  intro h hh hhF cK csp α A E ε hcsp h8 hcK hα hαr hA hE hε
  have hcKpos : 0 < cK := by linarith
  obtain ⟨L₁, hL₁, hcut⟩ := hcut cK csp α A E ε hcsp h8 (by linarith) hα hαr hA hE.le hε
  obtain ⟨T, hT₁, hT₂, hT₃⟩ : ∃ T : ℝ, A * (1 + E) * momentConst cK ≤ T ∧
      2 * a / cK ≤ T ∧ 4 * a / h ≤ T := by
    have h1 : 0 ≤ A * (1 + E) * momentConst cK := by
      have := momentConst_pos hcKpos
      positivity
    have h2 : 0 ≤ 2 * a / cK := by positivity
    have h3 : 0 ≤ 4 * a / h := by positivity
    refine ⟨A * (1 + E) * momentConst cK + 2 * a / cK + 4 * a / h, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨max (max L₁ 80) (⌈T⌉₊ + 1), by omega, ?_⟩
  intro L hL C_L hCL
  have hL80 : 80 ≤ L := by omega
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hLpos : (0 : ℝ) < L := zero_lt_one.trans_le hLone
  have hTL : T ≤ (L : ℝ) := by
    refine (Nat.le_ceil T).trans ?_
    exact_mod_cast (show ⌈T⌉₊ ≤ L by omega)
  have haK : a / L ≤ cK / 2 := by
    have h' := hT₂.trans hTL
    rw [div_le_iff₀ hcKpos] at h'
    rw [div_le_iff₀ hLpos]
    linarith
  have hah : a / L ≤ h / 2 / 2 := by
    have h' := hT₃.trans hTL
    rw [div_le_iff₀ hh] at h'
    rw [div_le_iff₀ hLpos]
    linarith
  obtain ⟨_, BR, _, _, href⟩ := CutReferenceForm.proof F h hh (by linarith)
  obtain ⟨bR, hbR, href⟩ := href C_L hCL
  obtain ⟨Cf, hCf, hfold⟩ := fold_entry_decay (rate := h / 2) (by positivity)
  obtain ⟨e, he, hsmall⟩ := Metric.eventually_nhds_iff.mp
    (eventually_Small hc₁ h r D BR Cf (L := L) (by omega))
  refine ⟨max bR (2 * C_L / e), hbR.trans (le_max_left _ _), ?_⟩
  intro b hb g hg hgL κ κ₀ K hRef hKsym hKsum hstrip
  subst hgL
  have hbpos : 0 < b := zero_lt_one.trans_le (hbR.trans ((le_max_left _ _).trans hb))
  have hδ : 0 ≤ C_L / b := by positivity
  have hδe : C_L / b < e := by
    have h' := (le_max_right _ _).trans hb
    rw [div_le_iff₀ he] at h'
    rw [div_lt_iff₀ hbpos]
    linarith
  have S : Small c₁ h r D BR Cf g.L (C_L / b) :=
    hsmall (y := C_L / b) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hδ])
  have hsymbol := (href b κ κ₀ ((le_max_left _ _).trans hb) hRef).2
  have P := pair_of_reference hh hδ hRef
  have hfree₀ := hfree κ₀ hRef.1
  have hbsym : (planeFold g.fine (convKer κ)).transpose = planeFold g.fine (convKer κ) :=
    Pair.fold_symm P.even _
  have hzsym : (planeFold g.fine (convKer κ₀)).transpose = planeFold g.fine (convKer κ₀) :=
    Pair.fold_symm P.even₀ _
  have hbsum : ∀ x, ∑ y, planeFold g.fine (convKer κ) x y = 0 :=
    Pair.fold_row (P.abs_summable hh.le) P.mass _
  have hzsum : ∀ x, ∑ y, planeFold g.fine (convKer κ₀) x y = 0 :=
    Pair.fold_row (P.abs_summable₀ hh.le) P.mass₀ _
  have hΔentry : ∀ x y,
      |(planeFold g.fine (convKer κ) - planeFold g.fine (convKer κ₀)) x y| ≤
        Cf * (C_L / b) * Real.exp (-(h / 2) * siteDist x y) := by
    rw [P.fold_sub hh.le]
    exact hfold hδ P.entry
  have hzentry : ∀ x y, |planeFold g.fine (convKer κ₀) x y| ≤
      Cz * B₀ * Real.exp (-(F.rate / 8 / 2) * siteDist x y) :=
    hfold₀ hB₀.le (fun z => by simpa [convKer, stepNorm] using hfree₀.2.2.1 0 z)
  have hΔlower : ∀ f : g.X → ℝ, -(BR * (C_L / b)) * dirichlet f ≤
      quadratic (planeFold g.fine (convKer κ) - planeFold g.fine (convKer κ₀)) f := by
    refine fun f => P.fold_lower hh (M := BR * (C_L / b)) (fun p hp => ?_) g.fine f
    rw [← mul_div_assoc]
    exact hsymbol p hp
  have main : ∀ K : Matrix g.X g.X ℝ, K.transpose = K → (∀ x, ∑ y, K x y = 0) →
      StripBound g.L α A E cK K (planeFold g.fine (convKer κ)) →
      IsQuadratic (c₁ / 2) B csp K ∧
      SparseDefect ε csp K (planeFold g.fine (convKer κ)) ∧
      (g.A φ K).transpose = g.A φ K ∧
      (∀ f, c₁ / 2 * (dirichlet f + (∑ x, f x ^ 2) / (g.L : ℝ) ^ 2) ≤
        quadratic (g.A φ K) f) ∧
      (∀ x, ∑ y, |g.A φ K x y| * (siteDist x y : ℝ) ^ 2 *
        Real.exp (a * siteDist x y / g.L) ≤ B) ∧
      g.A φ K * g.P φ K = (g.Q φ).transpose ∧
      g.PredictionBound φ K a B ∧ (∀ x, ∑ Y, g.P φ K x Y = 1) ∧
      ∀ x y, |g.C φ K x y| ≤ B * (g.L : ℝ) ^ 2 * Real.exp (-a * siteDist x y / g.L) := by
    intro K hKsym hKsum hstrip
    obtain ⟨K₀, hK₀⟩ : ∃ K₀ : Matrix g.X g.X ℝ,
        K₀ = planeFold g.fine (convKer κ₀) + (K - planeFold g.fine (convKer κ)) := ⟨_, rfl⟩
    have hdiff (x y : g.X) : K₀ x y - planeFold g.fine (convKer κ₀) x y =
        K x y - planeFold g.fine (convKer κ) x y := by
      rw [hK₀, Matrix.add_apply, add_sub_cancel_left, Matrix.sub_apply]
    have hKK : K - K₀ =
        planeFold g.fine (convKer κ) - planeFold g.fine (convKer κ₀) := by
      rw [hK₀]
      abel
    have hK₀sym : K₀.transpose = K₀ := by
      rw [hK₀, Matrix.transpose_add, Matrix.transpose_sub, hzsym, hbsym, hKsym]
    have hK₀sum : ∀ x, ∑ y, K₀ x y = 0 := by
      intro x
      simp only [hK₀, Matrix.add_apply, Matrix.sub_apply, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, hzsum, hbsum, hKsum, sub_self, add_zero]
    have hK₀strip : StripBound g.L α A E cK K₀ (planeFold g.fine (convKer κ₀)) := by
      intro x y
      rw [hdiff]
      exact hstrip x y
    obtain ⟨hquad, _, hsparse, _, _, _, _, hcoer, _, hCb, hCA, _, _, hPb, _, _, _⟩ :=
      hcut g hg (by omega) κ₀ K₀ hfree₀ hK₀sym hK₀sum hK₀strip
    have base : Base g φ K₀ c₁ B₁ csp r D := ⟨hquad, hcoer, hCb, hCA, hPb⟩
    have change : Change (K - K₀) (Cf * (C_L / b)) (h / 2) (BR * (C_L / b)) := by
      rw [hKK]
      exact ⟨hΔentry, hΔlower⟩
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := perturbed_observation hg (by omega) hφ K₀ K
      (B' := B) hc₁ ha hr hD har (half_pos hh) (by linarith) hah base change hKsym hKsum
      (mul_nonneg hCf.le hδ) S.entry S.form
      (le_of_eq_of_le (by ring) S.half) (le_of_eq_of_le (by ring) S.inv) hBB hBP hBC
    refine ⟨o1, ?_, o2, o3, ?_, o4, o5, o6, o7⟩
    · intro x l hl hR
      refine le_of_eq_of_le ?_ (hsparse x l hl hR)
      simp only [hdiff]
    · refine second_moment hg (by omega) hφ hBq.le ha.le (hQ g hg hL80) K
        (planeFold g.fine (convKer κ₀)) (K - planeFold g.fine (convKer κ))
        (planeFold g.fine (convKer κ) - planeFold g.fine (convKer κ₀)) (by abel)
        (mul_pos hCz hB₀).le (div_nonneg (mul_nonneg hA.le (by linarith)) hLpos.le)
        (mul_nonneg hCf.le hδ) hr₀ hcKpos (half_pos hh) ?_ haK hah hzentry
        (strip_entry hα hA.le hE.le hstrip) hΔentry ?_
      · have := div_le_self ha.le hLone
        linarith
      · have h2 : A * (1 + E) / g.L * momentConst cK ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one hLpos]
          exact hT₁.trans hTL
        have h3 : Cf * (C_L / b) * momentConst (h / 2) ≤ 1 :=
          le_of_eq_of_le (by ring) S.moment
        linarith
  have hself : StripBound g.L α A E cK (planeFold g.fine (convKer κ))
      (planeFold g.fine (convKer κ)) := by
    intro x y
    rw [sub_self, abs_zero]
    unfold stripWeight
    have := hE.le
    positivity
  obtain ⟨h1, h2⟩ := main K hKsym hKsum hstrip
  exact ⟨h1, (main _ hbsym hbsum hself).1, h2⟩

end SigmaModel
