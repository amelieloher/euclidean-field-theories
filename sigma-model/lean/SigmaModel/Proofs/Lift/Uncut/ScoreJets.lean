module

public import SigmaModel.Proofs.Lift.Uncut.Quadratic
public import SigmaModel.Proofs.Lift.Uncut.SourceJets
public import SigmaModel.Proofs.Lift.FlatScore.Proof

/-! Higher jets and the small value of the clipped perturbation score,
L3883–L3888, L3967 and L4016 (LiftUncutSmooth). -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore Filter Set
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L]

@[expose] def commonPerturbation (D : LiftStepData n L) (e : Sph n) (p : D.CommonCoords) : ℝ :=
  let V := D.chart.outputAt e p.1
  D.chart.perturbation V (D.chart.commonFrame e V *ᵥ p.2)

@[expose] def commonScore (D : LiftStepData n L) (e : Sph n) (i : LiftChart.Coord (Fine D) n)
    (p : D.CommonCoords) : ℝ :=
  coordDeriv i (fun z => commonPerturbation D e (p.1,z)) p.2

private theorem wide_area_jet (n r : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L), ChartReady D →
      ∀ (e : Sph n) (p : D.CommonCoords), ‖p.1‖ ≤ radius D →
        LiftFlatScore.JetAt r (chartArea D e) p (4*(L : ℝ)^2*K*D.strength^80) := by
  obtain ⟨A, hA, hclip⟩ := inputClip_jets n r
  obtain ⟨C, hC, hparents⟩ := parent_data n r
  obtain ⟨B, hB, hlog⟩ := LiftFlatScore.JetAt.compact (r := r) (f := Real.log)
    (isCompact_Icc (α := ℝ) (a := 1/2) (b := 1)) (fun x hx =>
      Real.contDiffAt_log.mpr (by linarith [hx.1] : x ≠ 0))
  let J := 1 + 2^r*A*A
  let K := r.factorial * B * J^r
  have hJ : 1 ≤ J := le_add_of_nonneg_right (by positivity)
  refine ⟨K, by positivity, ?_⟩
  intro L _ D hb e p hp
  have hs := hb.hs
  have ht := hb.scale_small
  obtain ⟨hc, _⟩ := hparents L D hb e p hp
  have ht₀ : 0 ≤ scale D := by unfold scale spinNoise radius; positivity
  have ht₁ : scale D ≤ 1/16 := ht.le.trans (by
    simpa only [one_div] using (inv_anti₀ (by norm_num : 0 < (16:ℝ))
      (show (16:ℝ) ≤ 8*(n+2:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])))
  have ht₂ : ‖scale D ^ 2‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  let f (x : Fine D) (v : D.CommonCoords) := 1 - scale D^2 * ‖inputClip D e x v‖^2
  have hjet (x : Fine D) : LiftFlatScore.JetAt r (f x) p J := by
    have ht := hclip L D e x p hs
    have hh : LiftFlatScore.JetAt r (fun v => ‖inputClip D e x v‖^2) p (2^r*A*A) := by
      simpa [real_inner_self_eq_norm_sq] using ht.inner ht
    have h := (hh.smul (scale D^2)).mono (mul_le_of_le_one_left (by positivity) ht₂)
    simpa [f, J, smul_eq_mul] using (LiftFlatScore.JetAt.const r (1:ℝ) p).sub h
  have hval (x : Fine D) : f x p ∈ Set.Icc (1/2:ℝ) 1 := by
    have hn := norm_unitClip_le (inputRaw D e x p)
    have hz : ‖inputClip D e x p‖ ≤ 2 := hn
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have htS : scale D^2 ≤ 1/256 := by nlinarith
    constructor
    · dsimp [f]
      have he := mul_le_mul htS hsq (by positivity) (by norm_num : 0 ≤ (1:ℝ)/256)
      nlinarith
    · exact sub_le_self _ (by positivity)
  have hper (x : Fine D) : LiftFlatScore.JetAt r (fun v => Real.log (f x v) / 2) p K := by
    have hh := (hjet x).comp (hlog _ (hval x))
    rw [max_eq_right hJ] at hh
    simpa only [div_eq_inv_mul, smul_eq_mul, Function.comp_apply, K] using
      (hh.smul (2:ℝ)⁻¹).mono (mul_le_of_le_one_left (by positivity) (by norm_num))
  have hE : chartArea D e =ᶠ[nhds p] fun v => ∑ x, Real.log (f x v) / 2 := by
    filter_upwards [coherent_at D hc] with q hq
    unfold chartArea
    refine Finset.sum_congr rfl fun x _ => ?_
    have hclip' : clippedTangent D e q x = radius D • modelTangent D e x q :=
      modelTangent_eq D (zero_lt_one.trans_le hs) (hq _)
    rw [hclip', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      modelTangent_norm D (zero_lt_one.trans_le hs) (hq _)]
    dsimp [f, scale]
    rw [mul_pow, mul_assoc]
  refine ((LiftFlatScore.JetAt.sum Finset.univ fun x _ => hper x).congr hE).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard := sites_card_bound L hs
  have hlogb : Real.log D.strength ≤ D.strength := by
    linarith [Real.log_le_sub_one_of_pos hb.positive]
  calc
    _ ≤ (4*(L : ℝ)^2*D.strength^80)*K := by
      refine mul_le_mul_of_nonneg_right (hcard.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hs) hlogb 80)
        (by positivity)
    _ = _ := by ring

private theorem wide_quad_jet (n L r : ℕ) [NeZero L] (φ : ℝ → ℝ)
    (A : ℕ → ℝ) (F : FormClass) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (D : LiftStepData n L), ChartReady D →
      D.grid.IsRegular A → D.grid = ordinaryGrid φ L → IsForm F D.form →
      ∀ (e : Sph n) (p : D.CommonCoords), ‖p.1‖ ≤ radius D →
        LiftFlatScore.JetAt r (fun u =>
          spinChartQuadratic (D.chart.precision (D.commonRead e u).2)
          (-D.chart.drift (D.commonRead e u).2) (flat (clippedTangent D e u))) p
          (K * D.strength^560) := by
  obtain ⟨C, hC, hread⟩ := wide_read_jets n r
  obtain ⟨J, hJ, hparent⟩ := parent_data n r
  let M := 1+C+J+4*(L:ℝ)^2+2*max F.upper 0
  have hLsq : 0 ≤ 4*(L:ℝ)^2 := by positivity
  have hFup := le_max_right F.upper 0
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith
  refine ⟨3*2^r*M^7, by positivity, ?_⟩
  intro D hb hg hgrid hform e p hp
  have hs := hb.hs
  have ht := hb.scale_small
  have hb' := hb.hb
  have hlogb : Real.log D.strength ≤ D.strength := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb')]
  obtain ⟨hc, hV⟩ := hparent L D hb
    e p hp
  let N := M*D.strength^80
  have hN : 1 ≤ N := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hb')
  have hMle : M ≤ N := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hb')
  have hK x y : ‖D.chart.kinetic x y‖ ≤ N :=
    (kinetic_entry_bound D hform x y).trans
      ((by dsimp [M]; linarith : 2*max F.upper 0 ≤ M).trans hMle)
  have hA j x : ‖D.chart.avg j x‖ ≤ N := (avg_entry_bound D hg hgrid j x).trans hN
  have hcard : 4*(L:ℝ)^2*Real.log D.strength^80 ≤ N := by
    dsimp [N]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (zero_le_one.trans hs) hlogb _) (by positivity)
      (by linarith)
    dsimp [M]
    linarith
  have hgN : ‖(spinNoise D.strength)⁻¹‖ ≤ N := by
    rw [spinNoise, inv_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h : Real.sqrt D.strength ≤ D.strength :=
      (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
    refine h.trans ?_
    exact (by simpa only [pow_one] using pow_le_pow_right₀ hb' (show 1 ≤ 80 by decide) :
      D.strength ≤ D.strength^80).trans (le_mul_of_one_le_left (by positivity) hM)
  have hu x : LiftFlatScore.JetAt r (fun v => clippedTangent D e v x) p N := by
    have hh := ((hread L D hb e p hp x).1.smul (radius D))
    refine (hh.congr ((coherent_at D hc).mono fun u hu =>
      modelTangent_eq D (zero_lt_one.trans_le hs) (hu _))).mono ?_
    rw [Real.norm_of_nonneg (by unfold radius; positivity)]
    dsimp [N, radius]
    calc
      _ ≤ D.strength^60*C := by gcongr
      _ ≤ D.strength^80*M := mul_le_mul (pow_le_pow_right₀ hb' (by decide)) (by
        dsimp [M]
        linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hv j : LiftFlatScore.JetAt r (fun v => ((D.commonRead e v).2 j : Amb n)) p N :=
    ((hV j).2.1).mono ((by dsimp [M]; linarith : J ≤ M).trans hMle)
  have htan : ∀ᶠ v in nhds p, ∀ x, inner ℝ ((D.commonRead e v).2
      (D.chart.parent x) : Amb n) (clippedTangent D e v x) = 0 :=
    Eventually.of_forall fun v x =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (spinChartClip (Real.log D.strength ^ 3)
          (spinChartProject ((D.commonRead e v).2 (D.chart.parent x))
            (D.chart.commonFrame e (D.commonRead e v).2 *ᵥ v.2) x)).property
  have h := quadratic_jet D.chart (fun u => (D.commonRead e u).2)
    (clippedTangent D e) p N hN hK hA ((sites_card_bound L hs).trans hcard)
    ((blocks_card_bound L hs).trans hcard) hgN hu hv htan
  refine h.mono ?_
  dsimp [N]
  rw [mul_pow, ← pow_mul]
  norm_num [mul_assoc]

/-- The perturbation itself has controlled high jets on the enlarged chart. -/
theorem commonPerturbation_jets (n L r : ℕ) [NeZero L] (hn : 3 ≤ n)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) :
    ∃ E : ℕ, ∀ Cjet : ℕ → ℝ, ∃ K : ℝ, 0 < K ∧
      ∀ (D : LiftStepData n L), ChartReady D → D.IsLocal φ A F σpoly Bpoly d Cjet →
      ∀ e (p : D.CommonCoords), ‖p.1‖ ≤ radius D →
        LiftFlatScore.JetAt r (commonPerturbation D e) p (K * D.strength ^ E) := by
  obtain ⟨C, hC, hread⟩ := joint_read_jet n r
  obtain ⟨E, hF⟩ := jointAction_jets n L r hn φ A F σpoly Bpoly d
  obtain ⟨B, hB, harea⟩ := wide_area_jet n r
  obtain ⟨J, hJ, hquad⟩ := wide_quad_jet n L r φ A F
  refine ⟨max E 560, fun Cjet => ?_⟩
  obtain ⟨K, hK, hact⟩ := hF Cjet
  let K₁ := r.factorial * K * C^r
  let K₂ := 4*(L:ℝ)^2*B
  refine ⟨K₁+K₂+J, by positivity, ?_⟩
  intro D hb hl e p hp
  have hlog := hb.log_ge
  have hs := hb.hs
  have hb' := hb.hb
  have htr := jointAction_trace D hn hl.2.1 hl.2.2.1 (by linarith)
  have hQ := hread L D hb e p hp
  have hcomp := hQ.comp (hact D hb' hs hl (D.commonRead e p).1 (D.commonRead e p).2)
  rw [max_eq_right hC] at hcomp
  have hsource : LiftFlatScore.JetAt r (fun u =>
      D.chart.action (D.commonRead e u).1 + D.chart.cost (D.commonRead e u).1
        (D.commonRead e u).2) p (K₁ * D.strength ^ E) := by
    refine (hcomp.congr (Eventually.of_forall fun u => (htr _ _).symm)).mono ?_
    dsimp [K₁]
    ring_nf
    exact le_rfl
  have hA := harea L D hb e p hp
  have hG := hquad D hb hl.2.1 hl.1 hl.2.2.1 e p hp
  have hh := (hsource.add hA).sub hG
  refine (hh.congr (Eventually.of_forall fun _ => rfl)).mono ?_
  change K₁ * D.strength ^ E + K₂ * D.strength ^ 80 + J * D.strength ^ 560 ≤ _
  calc
    _ ≤ K₁ * D.strength ^ max E 560 + K₂ * D.strength ^ max E 560 +
        J * D.strength ^ max E 560 := by gcongr <;> omega
    _ = _ := by ring

private theorem coordDeriv_joint_jet {I Y : Type} [Fintype I] [DecidableEq I]
    [Fintype Y] {r : ℕ} (i : I) (f : (Y → ℝ) × (I → ℝ) → ℝ)
    (p : (Y → ℝ) × (I → ℝ)) {B : ℝ} (hf : LiftFlatScore.JetAt (r+1) f p B) :
    LiftFlatScore.JetAt r (fun u => coordDeriv i (fun z => f (u.1,z)) u.2) p B := by
  let v : (Y → ℝ) × (I → ℝ) := (0, Pi.single i 1)
  let I' := ContinuousLinearMap.inr ℝ (Y → ℝ) (I → ℝ)
  have hv : ‖v‖ ≤ 1 := by
    change max ‖(0 : Y → ℝ)‖ ‖(Pi.single i 1 : I → ℝ)‖ ≤ 1
    simp [Pi.norm_single]
  have hd : LiftFlatScore.JetAt r (fderiv ℝ f) p B :=
    ⟨ContDiffAt.fderiv_right_succ (by exact_mod_cast hf.smooth), fun j hj => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hf.norm_le (j+1) (by omega)⟩
  let A := ContinuousLinearMap.apply ℝ ℝ v
  have hA : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    exact (L.le_opNorm v).trans (by
      simpa only [mul_one, one_mul] using mul_le_mul_of_nonneg_left hv (norm_nonneg L))
  refine ((hd.map A).mono (mul_le_of_le_one_left hf.nonneg hA)).congr ?_
  filter_upwards [hf.smooth.eventually (by simp)]
    with u hu
  have hI : HasFDerivAt (fun z : I → ℝ => (u.1,z)) I' u.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h := (hu.differentiableAt (by simp)).hasFDerivAt.comp u.2 hI
  have h' : HasFDerivAt (fun z => f (u.1,z)) (fderiv ℝ f u ∘SL I') u.2 := h
  rw [coordDeriv, h'.fderiv]
  rfl

/-- High joint jets of the clipped score have exponents uniform in the inverse order. -/
theorem commonScore_jets (n L r : ℕ) [NeZero L] (hn : 3 ≤ n)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) :
    ∃ E : ℕ, ∀ Cjet : ℕ → ℝ, ∃ K : ℝ, 0 < K ∧
      ∀ (D : LiftStepData n L), ChartReady D → D.IsLocal φ A F σpoly Bpoly d Cjet →
      ∀ e (p : D.CommonCoords), ‖p.1‖ ≤ radius D →
        ∀ i, LiftFlatScore.JetAt r (commonScore D e i) p (K * D.strength ^ E) := by
  obtain ⟨E, h⟩ := commonPerturbation_jets n L (r+1) hn φ A F σpoly Bpoly d
  refine ⟨E, fun Cjet => ?_⟩
  obtain ⟨K, hK, hdata⟩ := h Cjet
  exact ⟨K, hK, fun D hb hl e p hp i =>
    coordDeriv_joint_jet i (commonPerturbation D e) p (hdata D hb hl e p hp)⟩

/-- The score's value has only a logarithmic cost on the coherence box.
This is the lower-order input used to control the number of inverse factors. -/
theorem commonScore_value (n L : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) :
    ∃ a : ℕ, ∀ Cjet : ℕ → ℝ, ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.IsLocal φ A F σpoly Bpoly d Cjet →
      ∀ e (p : D.CommonCoords), ‖p.1‖ ≤ Real.log D.strength ^ 45 →
        ∀ i, ‖commonScore D e i p‖ ≤ K * Real.log D.strength ^ a := by
  obtain ⟨a, h⟩ := LiftFlatScore.proof n hn φ A F L hL σpoly (max 1 Bpoly) d hσ
    (by positivity)
  refine ⟨a, fun Cjet => ?_⟩
  obtain ⟨K, b₀, hK, hb₀, hdata⟩ := h Cjet
  refine ⟨K, b₀, hK, hb₀, fun D hb hl e p hp i => ?_⟩
  have hl' : D.IsLocal φ A F σpoly (max 1 Bpoly) d Cjet := by
    obtain ⟨hg, hr, hform, hcov, hcoef, hsym, hrem, hinv, hwords⟩ := hl
    exact ⟨hg, hr, hform, hcov, fun j hj => ⟨(hcoef j hj).1, fun S =>
      ((hcoef j hj).2 S).trans (le_max_right _ _)⟩, hsym, hrem, hinv, hwords⟩
  have hh := (hdata D hb hl' e i).2 0 (by decide) p hp
  have hb' : 1 ≤ D.strength := (Real.one_le_exp (by norm_num)).trans (hb₀.le.trans hb)
  have hs : 0 ≤ Real.log D.strength := Real.log_nonneg hb'
  refine (by simpa only [norm_iteratedFDeriv_zero, commonScore, commonPerturbation] using hh :
    ‖commonScore D e i p‖ ≤ K * D.strength⁻¹ * Real.log D.strength ^ a).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hK.le (inv_le_one_of_one_le₀ hb')) (by positivity)

end

end SigmaModel.LiftUncutSmoothProof


