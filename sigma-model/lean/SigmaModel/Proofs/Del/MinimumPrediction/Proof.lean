module

public import SigmaModel.Statements.Del.Reverse
import SigmaModel.Proofs.Compact.Minimum.Minimum
import SigmaModel.Proofs.Compact.LocalCentres.Majorant
import SigmaModel.Proofs.Compact.LocalCentres.PredictionTaylor
import SigmaModel.Proofs.Compact.LocalCentres.Rotation
import SigmaModel.Proofs.Compact.Fold.FoldContract
import SigmaModel.Proofs.Compact.Force.Prediction
import SigmaModel.Proofs.Pred.Incoming.Regular
import SigmaModel.Proofs.Stiff.DiskExtension.Geometry
import SigmaModel.Proofs.Del.MinimumPrediction.RegularLocality

/-!
# `DelMinimumPrediction`: the quadratic minimum bound, P2:L3762–3765

For block side large in terms of the profile and the constants `c`, `B`, `a`, `csp`, the
minimiser of the conditional energy is within `C dv²` of the prediction `PV`.

The proof does not repeat the force estimate of the paper. The minimum at chart radius `τ` has
second derivatives with exponential decay, uniformly in `τ`, is equal to `e` at the constant
field `e` and has there the first derivative of the normalised prediction. A second order Taylor
expansion (`CompactLocalCentres.refined_centre_uniform`), read at a chart radius of the size of
`dv`, gives the bound. So `b` need not be large in terms of `dv`.
-/

public section

open scoped Topology

namespace SigmaModel

open Compact CompactLocalCentres Stiff

namespace DelMinimumPrediction

/-- The step regularity with constants which are at least one. -/
private theorem stepRegular_max {R n : ℕ} [NeZero R] {τ rate b : ℝ} {M : ℕ → ℝ} {M' p : ℝ}
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (h : Pred.StepRegular τ rate b M M' p U K) :
    Pred.StepRegular τ rate b (fun k => max (M k) 1) (max M' 1) p U K := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun m hm hm8 I v hv q hq => ?_⟩
  obtain ⟨h1, h2⟩ := h.2.2.2 m hm hm8 I v hv q hq
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)),
    fun q' hq' j l hl => (h2 q' hq' j l hl).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- A minimum at a constant field is that constant. -/
private theorem minimum_const {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {I : Incoming g n}
    {τ b C rate : ℝ} (hτ : 0 < τ) (hreg : IsRegularEnergy τ C rate I.U)
    (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (hrow : ∀ x, ∑ Y, g.P φ I.K x Y = 1)
    (S : Config g.Y n → Config g.X n) (hmin : g.MinimumFamily φ b τ I S)
    (huniq : ∀ V ∈ chart (8 * τ), ∀ q, g.IsMinimum φ b τ I.K I.U V q → q = S V)
    (hclose : ∀ V ∈ chart (8 * τ), ∀ x, ‖(S V x : Amb n) - g.T φ I.K V x‖ < 1)
    (e : Sph n) (x : g.X) : S (fun _ => e) x = e := by
  have he : (fun _ => e : Config g.Y n) ∈ chart (8 * τ) := fun f => by
    simpa [chord] using hτ
  let a := (ℝ ∙ (e : Amb n)).reflection
  have hae : a (e : Amb n) = e :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hrot : rotConfig a (fun _ => e : Config g.Y n) = fun _ => e := by
    funext Y
    exact Subtype.ext hae
  have h := minimumFamily_rotate g φ I hτ hreg hdom S hmin huniq a _ he
  rw [hrot] at h
  have hfix : a (S (fun _ => e) x : Amb n) = (S (fun _ => e) x : Amb n) :=
    (congrArg Subtype.val (congrFun h x)).symm
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.reflection_eq_self_iff _).mp hfix)
  have hn : |t| = 1 := by
    have h1 := congrArg norm ht
    rwa [norm_smul, show ‖(e : Amb n)‖ = 1 by simp, mul_one, Real.norm_eq_abs,
      show ‖(S (fun _ => e) x : Amb n)‖ = 1 by simp] at h1
  have hc := hclose _ he x
  rw [T_const g φ I.K hrow x e, ← ht] at hc
  apply Subtype.ext
  rcases (abs_eq zero_le_one).mp hn with h1 | h1
  · rw [← ht, h1, one_smul]
  · exfalso
    rw [h1, neg_one_smul, ← neg_add', norm_neg, ← two_smul ℝ (e : Amb n), norm_smul,
      show ‖(e : Amb n)‖ = 1 by simp] at hc
    norm_num at hc

/-- The second order estimate, read at every chart radius at which `V` can be placed. -/
private theorem quadratic_of_radii {τ dv p N Bm e : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hdv : 0 ≤ dv) (hBm : 0 ≤ Bm) (hN : 0 ≤ N) (hp : 0 ≤ p) (hpd : p ≤ N * dv)
    (hpτ : p ≤ N * (4 * τ))
    (h : ∀ s : ℝ, 0 < s → s ≤ τ → (s = τ ∨ s = dv) → e ≤ Bm * (s ^ 2 * p + p ^ 2)) :
    e ≤ Bm * (4 * N + N ^ 2) * dv ^ 2 := by
  have hsq : p ^ 2 ≤ N ^ 2 * dv ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hp hpd 2
  have finish (s : ℝ) (hs : e ≤ Bm * (s ^ 2 * p + p ^ 2)) (h1 : s ^ 2 * p ≤ 4 * N * dv ^ 2) :
      e ≤ Bm * (4 * N + N ^ 2) * dv ^ 2 := by
    rw [mul_assoc]
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ hBm)
    rw [add_mul]
    exact add_le_add h1 hsq
  have hNd : 0 ≤ N * dv ^ 2 := mul_nonneg hN (sq_nonneg _)
  rcases hdv.eq_or_lt with h0 | h0
  · have hp0 : p = 0 := le_antisymm (by rw [← h0, mul_zero] at hpd; exact hpd) hp
    refine finish τ (h τ hτ le_rfl (Or.inl rfl)) ?_
    rw [hp0, mul_zero]
    linarith
  rcases le_or_gt dv τ with h1 | h1
  · refine finish dv (h dv h0 h1 (Or.inr rfl)) ?_
    have h2 : p ≤ N := hpd.trans (mul_le_of_le_one_right hN (h1.trans hτ1))
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg dv)).trans ?_
    linarith
  · refine finish τ (h τ hτ le_rfl (Or.inl rfl)) ?_
    have h2 : p ≤ 4 * N := hpτ.trans (by nlinarith)
    refine (mul_le_mul (pow_le_pow_left₀ hτ.le h1.le 2) h2 hp (sq_nonneg _)).trans_eq ?_
    ring

end DelMinimumPrediction

open DelMinimumPrediction

/-- **The quadratic minimum bound**, P2:L3762–3765. -/
theorem DelMinimumPrediction.proof : DelMinimumPrediction.Stmt := by
  intro d hd φ hφ c B a csp hc hB ha hcsp
  have hn : 3 ≤ d + 1 := by omega
  have hca : 0 < min c a := lt_min hc ha
  obtain ⟨L₀, hL₀, hmin⟩ := CompactMinimum.proof (d + 1) hn φ hφ (min c a) B csp hca hB hcsp
  refine ⟨L₀, hL₀, fun L hL M' p M => ?_⟩
  obtain ⟨Cr, rate, hCr, hrate, hreg⟩ := CutIncomingRegular.proof (d + 1) hn csp B hcsp hB
    (max (M 4) 1) (max M' 1) (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos)
  obtain ⟨D₁, η₁, τ₁, hD₁, hη₁, hτ₁, -, hmin⟩ := hmin L hL Cr rate hCr hrate
  obtain ⟨D₂, η₂, τ₂, hD₂, hη₂, hτ₂, -, hloc⟩ := locality_of_regular (d + 1) hn φ hφ
    (min c a) B csp hca hB hcsp L (hL₀.trans hL) Cr rate hCr hrate
  obtain ⟨w, hw, hw1, hw2, hw3⟩ : ∃ w : ℝ, 0 < w ∧ 2 * w < η₁ ∧ 2 * w < min c a ∧
      2 * w < η₂ := by
    refine ⟨min η₁ (min (min c a) η₂) / 4, div_pos (lt_min hη₁ (lt_min hca hη₂))
      four_pos, ?_⟩
    have h0 : 0 < min η₁ (min (min c a) η₂) := lt_min hη₁ (lt_min hca hη₂)
    have h1 := min_le_left η₁ (min (min c a) η₂)
    have h2 := (min_le_right η₁ (min (min c a) η₂)).trans (min_le_left _ _)
    have h3 := (min_le_right η₁ (min (min c a) η₂)).trans (min_le_right _ _)
    refine ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨Bm, hBm, hmaj⟩ := refined_centre_uniform CompactFoldContract.proof (d + 1) hn
    w η₁ (min c a) η₂ D₁ B D₂ hw hw1 hw2 hw3 hD₁ hB hD₂.le
  obtain ⟨Br, hBr, hrad⟩ := CompactForce.predict_radial (n := d + 1) (φ := φ) hca hB
  obtain ⟨N, hN, hbond⟩ := CentreDiskExtension.torus_bond_exp_mass hw
  obtain ⟨τ₀, hτ₀, h01, h02, h03, h04⟩ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ τ₁ ∧ τ₀ ≤ τ₂ ∧
      τ₀ * (16 * Br + 16) ≤ 1 ∧ τ₀ ≤ 1 / 2 := by
    refine ⟨min (min τ₁ τ₂) (min (1 / (16 * Br + 16)) (1 / 2)),
      lt_min (lt_min hτ₁ hτ₂) (lt_min (by positivity) (by norm_num)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_,
      (min_le_right _ _).trans (min_le_right _ _)⟩
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨Bm * (4 * N + N ^ 2) + Br, τ₀, by positivity, hτ₀, by linarith, ?_⟩
  intro Cc ac Ch ch vh Ader j g D hgL hDφ hτle hInput Sstar hS V hV dv hdv hVdv x
  obtain ⟨hg, -, htests, hprec, hquad, hstep, hb, -, -⟩ := hInput
  obtain ⟨-, -, -, -, hP1, hpred⟩ := hprec
  rw [hDφ] at hS hP1 hpred ⊢
  have hτ : 0 < D.tests.τ := htests.2.2.2.2.1
  generalize D.tests.τ = τ at hτ hτle hstep hb hS hV
  generalize D.b = b at hstep hb hS
  generalize D.incoming = I at hquad hstep hS hP1 hpred ⊢
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hfine : 3 ≤ g.fine := by
    obtain ⟨h1, h2, h3, -⟩ := hg
    nlinarith
  have hR : IsRegularEnergy τ Cr rate I.U :=
    hreg g.fine hfine b τ p _ hb0 hτ rfl I.U I.K (stepRegular_max hstep) hquad.2.2.2
  have hQ : IsQuadratic (min c a) B csp I.K := by
    refine ⟨hquad.1, hquad.2.1, fun f => le_trans ?_ (hquad.2.2.1 f), hquad.2.2.2⟩
    refine mul_le_mul_of_nonneg_right (by linarith [min_le_left c a]) ?_
    unfold dirichlet
    positivity
  have hPB : g.PredictionBound φ I.K (min c a) B := fun x Y μ => (hpred x Y μ).trans <| by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le
    have h1 := min_le_right c a
    have h2 : (0 : ℝ) ≤ siteDist (g.index x) Y := Nat.cast_nonneg _
    nlinarith
  have hP (x : g.X) (Y : g.Y) :
      |g.P φ I.K x Y| ≤ B * Real.exp (-(min c a) * siteDist (g.index x) Y) :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans (hPB x Y 0)
  obtain ⟨hdom, S, hSfam, huniq, -, hclose, hsmooth, hjets, hfirst⟩ :=
    hmin τ hτ (hτle.trans h01) b hb g hg hgL I hR hstep.2.2.1 hQ hPB
  have hV8 : V ∈ chart (8 * τ) := fun e => (hV e).trans_le (by linarith)
  rw [huniq V hV8 _ (hS V hV8)]
  have hconst := minimum_const hτ hR hdom hP1 S hSfam huniq
    (fun V hV x => (hclose V hV x).trans (by linarith))
  -- the minimum against the normalised prediction
  have hchord (e : Bond g.coarse) : chord V e ≤ 4 * τ := (hV e).le
  have hmajor (u : ℝ) (hu : 0 ≤ u) (h : ∀ e : Bond g.coarse, chord V e ≤ u) :
      g.majorant w V x ≤ N * u := by
    unfold Grid.majorant
    refine (Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (h e) (Real.exp_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hbond g.coarse (g.index x)) hu
  have hmajor0 : 0 ≤ g.majorant w V x :=
    Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hST : ‖(S V x : Amb (d + 1)) - g.T φ I.K V x‖ ≤
      Bm * (4 * N + N ^ 2) * dv ^ 2 := by
    refine quadratic_of_radii hτ (by linarith) hdv hBm.le hN.le hmajor0 (hmajor dv hdv hVdv)
      (hmajor (4 * τ) (by positivity) hchord) fun s hs hsτ hsd => ?_
    have hVs : V ∈ chart (4 * s) := by
      rcases hsd with h | h
      · rw [h]
        exact hV
      · exact fun e => (hVdv e).trans_lt (by rw [h] at hs ⊢; linarith)
    have hsub : ambientChart (n := d + 1) (chart (R := g.coarse) (8 * s)) ⊆
        ambientChart (chart (8 * τ)) := by
      rintro v ⟨hv, h⟩
      exact ⟨hv, fun e => (h e).trans_le (by linarith)⟩
    have h8 (W : Config g.Y (d + 1)) (hW : W ∈ chart (8 * s)) : W ∈ chart (8 * τ) :=
      fun e => (hW e).trans_le (by linarith)
    have h4 (W : Config g.Y (d + 1)) (hW : W ∈ chart (4 * s)) : W ∈ chart (4 * τ) :=
      fun e => (hW e).trans_le (by linarith)
    have ht : 0 < min (s ^ 4) (min (s / 16) (1 / 4)) :=
      lt_min (pow_pos hs 4) (lt_min (by positivity) (by norm_num))
    refine hmaj g φ I.K hP1 hP s _ hs ht ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _) x (fun W => S W x)
      (fun W => S W x) ((hsmooth x).mono hsub) ((hsmooth x).mono hsub) ?_ ?_
      (fun e => hconst e x) (fun e Y v => hfirst e x Y v) ?_ ?_ V hVs
    · intro W hW m hm hm2 J v hv
      have h := hjets W (h8 W hW) x m hm (hm2.trans (by norm_num)) J v hv
      exact ⟨h, h⟩
    · intro W _
      rw [sub_self, norm_zero]
      exact sq_nonneg _
    · intro W hW W' hW' l hl hag
      exact hloc τ hτ (hτle.trans h02) b hb g I hg hgL hR hstep.2.2.1 hQ hPB hdom S hSfam
        W (h4 W hW) W' (h4 W' hW') x l hl hag
    · intro W hW
      refine ((hrad g I.K hP1 hPB (4 * s) (by positivity) W (fun e => (hW e).le) x).1).trans ?_
      have h1 : s * (16 * Br + 16) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hsτ.trans hτle) (by positivity)).trans h03
      nlinarith
  -- the normalisation of the prediction
  have hTP : ‖g.T φ I.K V x - g.predict φ I.K V x‖ ≤ Br * dv ^ 2 := by
    have h1 := hrad g I.K hP1 hPB (4 * τ) (by positivity) V hchord x
    have h2 := (hrad g I.K hP1 hPB dv hdv V hVdv x).2
    have h3 : τ * (16 * Br + 16) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hτle (by positivity)).trans h03
    have h4 : ‖g.predict φ I.K V x - (V (g.index x) : Amb (d + 1))‖ ≤ 1 / 4 :=
      h1.1.trans (by nlinarith)
    have h5 := (abs_norm_sub_norm_le (g.predict φ I.K V x)
      (V (g.index x) : Amb (d + 1))).trans h4
    rw [show ‖(V (g.index x) : Amb (d + 1))‖ = 1 by simp, abs_le] at h5
    have hpos : 0 < ‖g.predict φ I.K V x‖ := by linarith [h5.1]
    have he : g.T φ I.K V x - g.predict φ I.K V x =
        (‖g.predict φ I.K V x‖⁻¹ - 1) • g.predict φ I.K V x := by
      rw [sub_smul, one_smul]
      rfl
    rw [he, norm_smul, Real.norm_eq_abs]
    nth_rewrite 2 [← abs_of_pos hpos]
    rw [← abs_mul, sub_mul, inv_mul_cancel₀ hpos.ne', one_mul, abs_sub_comm]
    exact h2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g.T φ I.K V x) _).trans ?_
  rw [add_mul]
  exact add_le_add hST hTP

end SigmaModel
