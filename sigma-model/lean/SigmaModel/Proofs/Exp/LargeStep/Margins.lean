module

public import SigmaModel.Proofs.Exp.LargeStep.Scales
public import SigmaModel.Proofs.Exp.LargeStep.Chart
public import SigmaModel.Proofs.Exp.LargeStep.PredictedSymmetry
public import SigmaModel.Proofs.Exp.LargeStep.IncidentGeometry
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-!
# Margins (L1350, L1405, L1583–L1584)

The centre estimate holds for both orientations of an incident bond by a half-turn.
The graph-chart perturbation moves each sampled spin by at most four times the noise scale.
-/

public section

open scoped Matrix

namespace SigmaModel
namespace Margins

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private def CentreEstimate (C : ℝ) : Prop :=
  ∀ (s : StepState n G G') (o : G'),
    wide X.g X.T' X.M 1 {o} ⊆ s.B → X.IsGood s (wide X.g X.T' X.M 1 {o}) →
    ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)) →
      (∀ x ∈ X.sites {o}, ‖X.mu s x‖ ≤ C * X.u ∧ ∀ μ, X.g.side *
        ‖(X.predicted s (X.T.tip (x, μ)) : Amb n) - X.predicted s x‖ ≤ C * X.u) ∧
      ‖(s.V o : Amb n) - X.g.mean fun k =>
        (X.predicted s (X.T.siteOf X.g X.T' o k) : Amb n)‖ ≤ C * X.u

private theorem incident_centre_diff {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') {β β' : EdgeCoef}
    (hO : X.O.root = edgeKer β) (hO' : X.O.root' = edgeKer β')
    (hβ : β.IsTurnInvariant) (hβ' : β'.IsTurnInvariant) (ha : X.O.avg = X.g.avg)
    (hM : X.O.IsCovariant X.g) (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    {C : ℝ} (hC : CentreEstimate X C) (hC' : CentreEstimate (reflected X) C)
    (s : StepState n G G') (o : G')
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hGood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hNear : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (e : EdgeOf G) (he : X.T.blockOf X.g X.T' e.1 = o ∨
      X.T.blockOf X.g X.T' (X.T.tip e) = o) :
    (X.g.side : ℝ) * ‖(X.predicted s (X.T.tip e) : Amb n) - X.predicted s e.1‖ ≤ C * X.u := by
  classical
  rcases he with he | he
  · exact (hC s o hB hGood hNear).1 e.1
      ((mem_sites_iff_parent X hg.lawful hc {o} e.1).2 (Finset.mem_singleton.mpr he)) |>.2 e.2
  · let Y := reflected X
    let t := turnState X s
    have hw : wide Y.g Y.T' Y.M 1 {-o} =
        (wide X.g X.T' X.M 1 {o}).map (Equiv.neg G').toEmbedding := by
      ext y
      obtain ⟨z,rfl⟩ := (Equiv.neg G').surjective y
      change -z ∈ wide X.g (reflected X).T' X.M 1 {-o} ↔ _
      simpa using wide_turn X o z
    have hB' : wide Y.g Y.T' Y.M 1 {-o} ⊆ t.B := by
      rw [hw]
      exact Finset.map_subset_map.mpr hB
    have hg' : Y.IsGood t (wide Y.g Y.T' Y.M 1 {-o}) := by
      rw [hw]
      exact isGood_turn X s _ hGood
    have hn' : ¬ Y.Near t.m 4 (Y.g.blockPlace (Y.T'.lift (-o))) := by
      change ¬ Y.Near t.m 4 (X.g.blockPlace ((reflectPeriods X.T' 0).lift (-o)))
      rw [reflect_coarse_lift, blockPlace_half]
      have h := near_turn X hc s 4 (X.g.blockPlace (X.T'.lift o)) 0 (map_zero _)
      simpa only [nsmul_zero, add_zero] using (not_congr h).2 hNear
    have hb : Y.T.blockOf Y.g Y.T' (edgeTurn X e).1 = -o := by
      rw [reflect_base X]
      change (reflected X).T.blockOf X.g (reflected X).T' (siteTurn X (X.T.tip e)) = -o
      rw [reflect_blockOf X hg.lawful, he]
    have hsite : (edgeTurn X e).1 ∈ Y.sites {-o} :=
      (mem_sites_iff_parent Y hg.lawful hc {-o} _).2 (Finset.mem_singleton.mpr hb)
    have hh := (hC' t (-o) hB' hg' hn').1 _ hsite |>.2 (edgeTurn X e).2
    change (X.g.side : ℝ) *
      ‖(Y.predicted t (Y.T.tip (edgeTurn X e)) : Amb n) -
        Y.predicted t (edgeTurn X e).1‖ ≤ C * X.u at hh
    rw [reflect_tip X, reflect_base X] at hh
    change (X.g.side : ℝ) * ‖((reflected X).predicted (turnState X s) (siteTurn X e.1) : Amb n) -
      (reflected X).predicted (turnState X s) (siteTurn X (X.T.tip e))‖ ≤ C * X.u at hh
    rw [predicted_turn X hg hc hO hO' hβ hβ' ha hM hex s e.1,
      predicted_turn X hg hc hO hO' hβ hβ' ha hM hex s (X.T.tip e), norm_sub_rev] at hh
    exact hh

private theorem incident (e : EdgeOf G) (o : G')
    (h : endWeight X.g X.T X.T' e o ≠ 0) :
    X.T.blockOf X.g X.T' e.1 = o ∨ X.T.blockOf X.g X.T' (X.T.tip e) = o := by
  classical
  by_contra! he
  exact h (by simp [endWeight,he.1,he.2])

private theorem sample_local_bound {B : Finset G'} {m : Finset (Mark G G')}
    {V : Config G' n} (η : Config (X.fixed B m) n) (Z : X.free B m × Fin n → ℝ)
    (t K C : ℝ) (hK : 1 ≤ K) (_hC : 0 ≤ C) (hu : 0 < X.u)
    (hsmall : (C + 2) * X.u ≤ 1/2) (hwindow : X.eps * X.p ≤ 2 * X.u)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (x : X.free B m)
    (hZ : ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x,i))‖ ≤ K⁻¹ * X.p)
    (hμ : ‖X.mu ⟨B,m,V,X.withFixed B m V η⟩ x‖ ≤ C * X.u) :
    ‖(X.sample B m V η (t • Z) x : Amb n) -
      X.predicted ⟨B,m,V,X.withFixed B m V η⟩ x‖ ≤ 4 * K⁻¹ * X.u := by
  have hK0 : 0 < K := by linarith
  have hi : K⁻¹ ≤ 1 := (inv_le_one₀ hK0).2 hK
  have hnoise : X.eps * (K⁻¹ * X.p) ≤ 2 * K⁻¹ * X.u := by
    rw [show X.eps * (K⁻¹ * X.p) = K⁻¹ * (X.eps * X.p) by ring]
    calc
      _ ≤ K⁻¹ * (2 * X.u) := mul_le_mul_of_nonneg_left hwindow (by positivity)
      _ = _ := by ring
  have hs : ‖X.mu ⟨B,m,V,X.withFixed B m V η⟩ x‖ + X.eps * (K⁻¹ * X.p) ≤ 1/2 := by
    have h' := mul_le_mul_of_nonneg_right hi hu.le
    nlinarith only [hμ,hnoise,hsmall,h']
  refine (sample_sub_predicted X B m V η Z x t (K⁻¹ * X.p) ht ht' hZ hs).trans ?_
  linarith

private theorem normalized_mean_le (a v : Amb n) (ha : ‖a‖ = 1)
    {D : ℝ} (hD : D < 1) (h : ‖a-v‖ ≤ D) :
    ‖a - ‖v‖⁻¹ • v‖ ≤ 2 * D := by
  have hv : ‖v‖ ≠ 0 := by
    intro hz
    rw [norm_eq_zero.mp hz,sub_zero,ha] at h
    linarith
  have hh : ‖v - ‖v‖⁻¹ • v‖ = |‖v‖ - 1| := by
    rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    calc
      _ = |1 - ‖v‖⁻¹| * |‖v‖| := by rw [abs_of_nonneg (norm_nonneg v)]
      _ = _ := by rw [← abs_mul, sub_mul, one_mul, inv_mul_cancel₀ hv]
  have ht := norm_sub_le_norm_sub_add_norm_sub a v (‖v‖⁻¹ • v)
  rw [hh] at ht
  have h' := abs_norm_sub_norm_le a v
  rw [ha,abs_sub_comm] at h'
  linarith

private theorem mean_diff_le {A : ℕ → ℝ} {g : StepGrid} (hg : g.IsRegular A)
    (f q : Lattice → Amb n) {d : ℝ} (h : ∀ k ∈ g.block, ‖f k - q k‖ ≤ d) :
    ‖g.mean f - g.mean q‖ ≤ d := by
  unfold StepGrid.mean
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ g.block, ‖g.weight k • f k - g.weight k • q k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ g.block, g.weight k * d := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (ObsEnergy.grid_weight_nonneg hg k)]
      exact mul_le_mul_of_nonneg_left (h k hk) (ObsEnergy.grid_weight_nonneg hg k)
    _ = d := by
      rw [← Finset.sum_mul, ← Finset.sum_coe_sort, ObsEnergy.grid_weight_sum hg, one_mul]

private theorem pointwise {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') {β β' : EdgeCoef}
    (hO : X.O.root = edgeKer β) (hO' : X.O.root' = edgeKer β')
    (hβ : β.IsTurnInvariant) (hβ' : β'.IsTurnInvariant) (ha : X.O.avg = X.g.avg)
    (hM : X.O.IsCovariant X.g) (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    {C K : ℝ} (hC0 : 0 < C) (hC : CentreEstimate X C) (hC' : CentreEstimate (reflected X) C)
    (hL : 32 * C ≤ (X.g.side : ℝ)) (hK : 256 ≤ K)
    (hS : (X.g.side : ℝ) + 1 ≤ X.M) (hu : 0 < X.u)
    (hur : X.u ≤ X.u' ∧ X.u' ≤ 2 * X.u)
    (hsmall : (3*C+10) * X.u ≤ 1/2) (hwindow : X.eps * X.p ≤ 2 * X.u)
    (hW : 16*(C+1) ≤ X.W) (hKc : 16*(C+1) ≤ X.Kc)
    (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)
    (η : Config (X.fixed B m) n) (Z : X.free B m × Fin n → ℝ) (o : G') (t : ℝ)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ B)
    (hGood : X.IsGood ⟨B,m,V,fun x => X.parent V x⟩ (wide X.g X.T' X.M 1 {o}))
    (hNear : ¬ X.Near m 4 (X.g.blockPlace (X.T'.lift o))) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hZ : ∀ x : X.free B m, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o} →
      ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x,i))‖ ≤ K⁻¹ * X.p) :
    let q := X.sample B m V η (t • Z)
    (∀ e : EdgeOf G, endWeight X.g X.T X.T' e o ≠ 0 → ‖X.T.diff q e‖ < X.u / 8) ∧
    ‖(V o : Amb n) - X.chosen (fun _ => none) q o‖ < X.W * X.u / 2 ∧
    ∀ x ∈ X.sites {o}, X.turnSq V q x < (X.Kc * X.u / 2) ^ 2 := by
  classical
  let s : StepState n G G' := ⟨B,m,V,X.withFixed B m V η⟩
  let U := wide X.g X.T' X.M 1 {o}
  let q := X.sample B m V η (t • Z)
  have hg' : X.IsGood s U := hGood
  have hn : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)) := hNear
  have hcents := hC s o hB hg' hn
  have hK0 : 0 < K := by linarith
  have hi : K⁻¹ ≤ 1 / 256 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hK
  have hCsmall : C * X.u ≤ 1/2 := by nlinarith only [hsmall, mul_nonneg hC0.le hu.le, hu]
  have hcentral (x : G) (hx : x ∈ X.sites {o}) :
      ‖(X.predicted s x : Amb n) - X.parent V x‖ ≤ 2 * C * X.u :=
    (predicted_parent_le X s x ((hcents.1 x hx).1.trans hCsmall)).trans
      (by linarith [(hcents.1 x hx).1])
  have hsample (x : X.free B m) (hx : X.T.blockOf X.g X.T' x ∈ U)
      (hμ : ‖X.mu s x‖ ≤ (3*C+8)*X.u) :
      ‖(q x : Amb n) - X.predicted s x‖ ≤ 4 * K⁻¹ * X.u :=
    sample_local_bound X η Z t K (3*C+8) (by linarith) (by linarith) hu
      (by simpa only [show 3*C+8+2 = 3*C+10 by ring] using hsmall) hwindow ht ht' x (hZ x hx) hμ
  have hsample_central (x : G) (hx : x ∈ X.sites {o}) :
      ‖(q x : Amb n) - X.predicted s x‖ ≤ 4*K⁻¹*X.u := by
    have hf := central_free X hg.lawful hc s o x hx hS hB hn
    have hparent : X.T.blockOf X.g X.T' x = o :=
      Finset.mem_singleton.mp ((mem_sites_iff_parent X hg.lawful hc {o} x).1 hx)
    apply hsample ⟨x,hf⟩
    · rw [hparent]
      have h := parent_mem_wide X hg.lawful hc (x,0) o (.inl hparent)
      simpa [hparent] using h.1
    · exact (hcents.1 x hx).1.trans (by nlinarith [mul_nonneg hC0.le hu.le])
  refine ⟨?_,?_,?_⟩
  · intro e he
    have ho := incident X e o he
    have hcb := incident_centre_diff X hg hc hO hO' hβ hβ' ha hM hex hC hC' s o hB hg' hn e ho
    have hside : (0 : ℝ) < X.g.side := by exact_mod_cast hg.lawful.side_pos
    have hch : ‖(X.predicted s (X.T.tip e) : Amb n) - X.predicted s e.1‖ ≤ X.u/32 := by
      apply le_of_mul_le_mul_left ?_ hside
      refine hcb.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right hL hu.le]
    have hc' : ‖(X.predicted s (X.T.tip e) : Amb n) - X.predicted s e.1‖ ≤ C*X.u := by
      exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hg.lawful.side_pos)).trans hcb
    have hp := parent_chord X hg.lawful hc s o e ho hS (hu.trans_le hur.1) hn hg'
    have hp' : ‖(X.parent V (X.T.tip e) : Amb n) - X.parent V e.1‖ ≤ 8*X.u := by
      exact hp.trans (by linarith [hur.2])
    have hmu (x y : G) (hx : x ∈ X.sites {o})
        (hxy : ‖(X.predicted s y : Amb n) - X.predicted s x‖ ≤ C*X.u)
        (hpar : ‖(X.parent V x : Amb n) - X.parent V y‖ ≤ 8*X.u) :
        ‖X.mu s y‖ ≤ (3*C+8)*X.u := by
      have hd := norm_sub_le_norm_sub_add_norm_sub (X.predicted s y : Amb n)
        (X.predicted s x : Amb n) (X.parent V y : Amb n)
      have hd' := norm_sub_le_norm_sub_add_norm_sub (X.predicted s x : Amb n)
        (X.parent V x : Amb n) (X.parent V y : Amb n)
      have hbound : ‖(X.predicted s y : Amb n) - X.parent V y‖ ≤ (3*C+8)*X.u := by
        linarith only [hd,hd',hxy,hpar,hcentral x hx]
      exact (mu_le_of_predicted X s y (by linarith [hbound,hsmall])).trans hbound
    have hmu_c (x : G) (hx : x ∈ X.sites {o}) : ‖X.mu s x‖ ≤ (3*C+8)*X.u :=
      (hcents.1 x hx).1.trans (by nlinarith [mul_nonneg hC0.le hu.le])
    have hμ : ‖X.mu s e.1‖ ≤ (3*C+8)*X.u ∧
        ‖X.mu s (X.T.tip e)‖ ≤ (3*C+8)*X.u := by
      rcases ho with h | h
      · have hx : e.1 ∈ X.sites {o} :=
          (mem_sites_iff_parent X hg.lawful hc {o} _).2 (Finset.mem_singleton.mpr h)
        refine ⟨hmu_c _ hx,hmu _ _ hx hc' ?_⟩
        rwa [norm_sub_rev]
      · have hx : X.T.tip e ∈ X.sites {o} :=
          (mem_sites_iff_parent X hg.lawful hc {o} _).2 (Finset.mem_singleton.mpr h)
        refine ⟨hmu _ _ hx ?_ hp', hmu_c _ hx⟩
        rwa [norm_sub_rev]
    obtain ⟨hf1,hf2⟩ := incident_free X hg.lawful hc s o e ho hS hB hn
    obtain ⟨hU1,hU2⟩ := parent_mem_wide X hg.lawful hc e o ho
    have h1 := hsample ⟨e.1,hf1⟩ hU1 hμ.1
    have h2 := hsample ⟨X.T.tip e,hf2⟩ hU2 hμ.2
    change ‖(q (X.T.tip e) : Amb n) - q e.1‖ < X.u/8
    have htri := norm_sub_le_norm_sub_add_norm_sub (q (X.T.tip e) : Amb n)
      (X.predicted s (X.T.tip e) : Amb n) (q e.1 : Amb n)
    have htri' := norm_sub_le_norm_sub_add_norm_sub (X.predicted s (X.T.tip e) : Amb n)
      (X.predicted s e.1 : Amb n) (q e.1 : Amb n)
    rw [norm_sub_rev (X.predicted s e.1 : Amb n) (q e.1 : Amb n)] at htri'
    nlinarith only [htri,htri',h1,h2,hch,mul_le_mul_of_nonneg_right hi hu.le,hu]
  · let v := X.g.mean (fun k => (q (X.T.siteOf X.g X.T' o k) : Amb n))
    let w := X.g.mean (fun k => (X.predicted s (X.T.siteOf X.g X.T' o k) : Amb n))
    have hmean : ‖v-w‖ ≤ 4*K⁻¹*X.u := by
      apply mean_diff_le hg
      intro k hk
      apply hsample_central
      classical
      exact Finset.mem_biUnion.mpr ⟨o, Finset.mem_singleton_self _,
        Finset.mem_image.mpr ⟨k,hk,rfl⟩⟩
    have hbound : ‖(V o : Amb n) - v‖ ≤ (C+1)*X.u := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (V o : Amb n) w v
      rw [norm_sub_rev w v] at htri
      have hcmean := hcents.2
      change ‖(V o : Amb n) - w‖ ≤ C * X.u at hcmean
      linarith only [htri,hmean,hcmean,mul_le_mul_of_nonneg_right hi hu.le,hu]
    have hD : (C+1)*X.u < 1 := by nlinarith only [hsmall,mul_nonneg hC0.le hu.le,hu]
    have hnorm := normalized_mean_le (V o : Amb n) v (by simp) hD hbound
    change ‖(V o : Amb n) - ‖v‖⁻¹ • v‖ < X.W * X.u / 2
    nlinarith only [hnorm,mul_le_mul_of_nonneg_right hW hu.le,
      mul_pos (show 0 < C+1 by linarith) hu]
  · intro x hx
    have htri := norm_sub_le_norm_sub_add_norm_sub (q x : Amb n)
      (X.predicted s x : Amb n) (X.parent V x : Amb n)
    have hbound : ‖(q x : Amb n) - X.parent V x‖ < X.Kc * X.u/2 := by
      nlinarith only [htri,hsample_central x hx,hcentral x hx,
        mul_le_mul_of_nonneg_right hi hu.le,mul_le_mul_of_nonneg_right hKc hu.le,
        mul_pos hC0 hu,hu]
    have hk : 0 ≤ X.Kc := by linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).2 hbound

private theorem lower_regular {r : ℕ} {K K' δ κ : ℝ}
    (h : X.IsRegular r K' δ κ true) (hK : K ≤ K') : X.IsRegular r K δ κ true := by
  refine ⟨h.coarse,?_,h.order,h.smooth,h.cover,h.small,h.small'⟩
  intro z hz hp
  exact (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)).trans (h.long z hz hp)

private theorem scale_small {J : ℝ} (h : X.toStepData.IsLarge 1 J) (_hJ : 1 ≤ J)
    {C : ℝ} (hC : 0 < C) (hJ' : 4*(3*C+10) ≤ J) :
    (3*C+10)*X.u ≤ 1/2 := by
  have hε : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hep : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hj : 0 ≤ J := by linarith
  have hsmall : J * X.big * X.eps ≤ 1 := by simpa using h.small
  have h1 : J * X.eps * X.p ≤ 1 := by
    calc
      _ ≤ J * X.eps * X.big := mul_le_mul_of_nonneg_left hep (mul_nonneg hj hε)
      _ = J * X.big * X.eps := by ring
      _ ≤ _ := hsmall
  have hp := h.window.2
  have h2 := mul_le_mul_of_nonneg_left hp hj
  have h3 := mul_le_mul_of_nonneg_right hJ' h.ratioU.1.le
  nlinarith only [h1,h2,h3]

/-- Samples with small tangent noise lie in the strict interiors of the cutoffs. -/
theorem proof_of (hScales : LargeScales.Stmt) (hCentre : CentreChords.Stmt) : Margins.Stmt := by
  intro n Cl hn hvalid
  have hLarge := LargeStep.proof_of hScales
  obtain ⟨C,hC,h⟩ := hCentre n Cl hn hvalid
  obtain ⟨m,L₀,P₀,h⟩ := h
  obtain ⟨P₁,hLarge⟩ := hLarge n 1 Cl hn
  let L₁ := max L₀ (max 2 ⌈32*C⌉₊)
  refine ⟨m,L₁,max P₀ P₁,?_⟩
  intro L hL σ a
  have hL₀ : L₀ ≤ L := (le_max_left _ _).trans hL
  have hL2 : 2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLC : 32*C ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast
      ((le_max_right 2 ⌈32*C⌉₊).trans ((le_max_right L₀ _).trans hL)))
  obtain ⟨W₀,hW₀,h⟩ := h L hL₀ σ a
  refine ⟨max W₀ (16*(C+1)),le_max_of_le_left hW₀,?_⟩
  intro W hW
  obtain ⟨K₀,hK₀,h⟩ := h W ((le_max_left _ _).trans hW)
  refine ⟨max K₀ (16*(C+1)),le_max_of_le_left hK₀,?_⟩
  intro Kc hKc
  obtain ⟨K,hK,h⟩ := h Kc ((le_max_left _ _).trans hKc)
  let K' := max K 256
  let J : ℝ := max 1 (max (5*(L : ℝ)+1) (4*(3*C+10)))
  have hJ : 1 ≤ J := le_max_left _ _
  refine ⟨K',hK.trans (le_max_left _ _),?_⟩
  intro P hP
  obtain ⟨H₀,h⟩ := h P ((le_max_left _ _).trans hP)
  obtain ⟨H₁,hLrg⟩ := hLarge P ((le_max_right _ _).trans hP) L hL2 J hJ
  refine ⟨max H₀ H₁,?_⟩
  intro H hH k hk X₀ hX₀ 𝕜 _ G G' _ _ X r δ κ hX hreg
  subst X₀
  have hlarge := hLrg H ((le_max_right _ _).trans hH) σ a W Kc k hk X.toStepData hX₀
  have hcentre := h H ((le_max_left _ _).trans hH) k hk X.toStepData hX₀
  have hregK := lower_regular X hreg (le_max_left _ _)
  have hCentreX : CentreEstimate X C := hcentre 𝕜 G G' X r δ κ rfl hregK
  have hCentreY : CentreEstimate (reflected X) C :=
    hcentre 𝕜 G G' (reflected X) r δ κ rfl (reflect_regular X hregK)
  obtain ⟨ε,κ₀,C₀,hS,hkern,_⟩ := hX₀.kernels
  have hside1 : (L : ℝ) ≤ X.g.side := by
    rcases hX₀.side with hside | hside
    · exact_mod_cast (le_of_eq hside.symm)
    · rw [hside]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) L]
  have hside2 : (X.g.side : ℝ) ≤ 5*(L : ℝ) := by
    rcases hX₀.side with hside | hside
    · rw [hside]
      linarith
    · rw [hside]
      push_cast
      exact le_rfl
  have hM : (X.g.side : ℝ)+1 ≤ X.M :=
    (add_le_add_left hside2 1).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans hlarge.range.1)
  have hhex : X.O.IsExact unitStep unitStep X.S.c₀ := by
    rw [show X.S.c₀ = Cl.c₀ by rw [hS]; rfl]
    exact hkern.exact
  have hW' : 16*(C+1) ≤ X.W := by rw [hX₀.scaleW]; exact (le_max_right _ _).trans hW
  have hKc' : 16*(C+1) ≤ X.Kc := by rw [hX₀.scaleK]; exact (le_max_right _ _).trans hKc
  have hsmall := scale_small X hlarge hJ hC
    ((le_max_right _ _).trans (le_max_right _ _))
  exact pointwise X hkern.grid hreg.coarse hkern.step.2.2.2.1 hkern.step.2.2.2.2
    hkern.root.turn hkern.root'.turn hkern.step.2.2.1 hkern.covariant hhex
    hC hCentreX hCentreY (hLC.trans hside1) (le_max_right _ _) hM hlarge.ratioU.1
    hlarge.ratioU.2 hsmall hlarge.window.1 hW' hKc'

end Margins
end SigmaModel
