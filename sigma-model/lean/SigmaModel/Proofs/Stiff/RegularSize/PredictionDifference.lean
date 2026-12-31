module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Compact.Force.Prediction
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Proofs.Compact.Minimum.Geometry
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry

/-! # Fine path differences of the prediction for RegularSizeEstimate (P2:L2659–2663). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Bg Bg.PathGeometry

/-- Move a prediction weight from a fine site back to the anchor of its path. -/
theorem fine_distance_weight_shift {g : Grid} (hg : g.Legal) {a : ℝ} (ha : 0 ≤ a)
    (x u : g.X) (Y : g.Y) {N : ℕ} (hu : siteDist x u ≤ N) :
    -a * siteDist (g.index u) Y ≤
      2 * a + a * N / g.L - a * siteDist (g.index x) Y := by
  have hL : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have h0 := Pred.Distance.finite_index_dist g hg x u
  have hu' : (siteDist x u : ℝ) ≤ N := by exact_mod_cast hu
  have h1 : (siteDist (g.index x) (g.index u) : ℝ) - 2 ≤ N / g.L :=
    (le_div_iff₀ hL).mpr (by linarith)
  have h2 : (siteDist (g.index x) Y : ℝ) ≤
      siteDist (g.index x) (g.index u) + siteDist (g.index u) Y := by
    exact_mod_cast (dist_triangle (g.index x) (g.index u) Y)
  have h3 := mul_le_mul_of_nonneg_left
    (show (siteDist (g.index x) Y : ℝ) ≤ 2 + N / g.L + siteDist (g.index u) Y
      by linarith) ha
  rw [mul_add, mul_add, ← mul_div_assoc] at h3
  linarith

/-- The labelled prediction derivative can be telescoped along a shortest fine path
while keeping the decay from the initial block to the observation label. -/
theorem prediction_difference {g : Grid} (hg : g.Legal) {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    {φ K} (hP : g.PredictionBound φ K a B) (x y : g.X) (Y : g.Y) :
    |g.P φ K y Y - g.P φ K x Y| ≤ B / g.L * siteDist x y *
      Real.exp (2*a + a*siteDist x y/g.L - a*siteDist (g.index x) Y) := by
  let f (u : g.X) := g.P φ K u Y
  let N := (coordinatePath (centeredSite (y-x))).length
  let W := B/g.L * Real.exp (2*a + a*N/g.L - a*siteDist (g.index x) Y)
  have hL : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have hb (u : g.X) (hu : siteDist x u ≤ N) (μ : Fin 2) :
      |f (u + step g.fine g.fine μ) - f u| ≤ W := by
    have hp := (le_add_of_nonneg_left (abs_nonneg (g.P φ K u Y))).trans (hP u Y μ)
    have h₁ : |f (u + step g.fine g.fine μ) - f u| ≤
        B/g.L * Real.exp (-a*siteDist (g.index u) Y) := by
      rw [mul_comm (B/g.L), ← mul_div_assoc, le_div_iff₀ hL]
      simpa only [f, mul_comm] using hp
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (fine_distance_weight_shift hg ha x u Y hu)) (by positivity))
  have hi (i : Fin N) : ‖pathIncrement f x y i‖ ≤ W := by
    have he := bond_vertices x y i
    dsimp only at he
    unfold pathIncrement
    split at he
    · rename_i hsign
      rw [ite_eq_left hsign, Real.norm_eq_abs]
      exact hb _ (by rw [he.1, dist_vertex x y i.isLt.le]; exact i.isLt.le) _
    · rename_i hsign
      rw [ite_eq_right hsign, norm_neg, Real.norm_eq_abs]
      exact hb _ (by rw [he.1, dist_vertex x y i.isLt]; exact i.isLt) _
  have ht := norm_sum_le Finset.univ (fun i : Fin N => pathIncrement f x y i)
  rw [sum_pathIncrement, Real.norm_eq_abs] at ht
  refine ht.trans ?_
  calc
    _ ≤ ∑ _i : Fin N, W := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [W, N]
      rw [path_length]
      ring

/-- Subtract the spin at the anchor block before taking the fine difference.
The row-sum identity makes the subtraction exact. -/
theorem prediction_chord_difference {n : ℕ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid), g.Legal → ∀ φ K,
    (∀ x, ∑ Y, g.P φ K x Y = 1) → g.PredictionBound φ K a B →
    ∀ {τ : ℝ}, 0 ≤ τ → ∀ V : Config g.Y n, (∀ e, chord V e ≤ τ) →
    ∀ x y : g.X, ‖g.predict φ K V y - g.predict φ K V x‖ ≤
      C * τ / g.L * siteDist x y := by
  classical
  obtain ⟨C₀, hC₀, hsum⟩ := CompactForce.radial_moment a ha 1
  let C := (1+B) * C₀
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro g hg φ K hrow hp τ hτ V hV x y
  have hL : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  apply CompactForce.path_lipschitz (g.predict φ K V) _ x y
  intro u μ
  let v := u + step g.fine g.fine μ
  let P (Y : g.Y) := g.P φ K v Y - g.P φ K u Y
  have he :
      g.predict φ K V v - g.predict φ K V u =
        ∑ Y, P Y • ((V Y : Amb n) - (V (g.index u) : Amb n)) := by
    simp only [Grid.predict, P, sub_smul, smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, ← Finset.sum_smul, hrow, hrow]
    abel
  change ‖g.predict φ K V v - g.predict φ K V u‖ ≤ C * τ / g.L
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ Y, (B*τ/g.L) *
        ((1+(siteDist (g.index u) Y : ℝ)) * Real.exp (-a*siteDist (g.index u) Y)) := by
      apply Finset.sum_le_sum
      intro Y _
      have h₁ : |P Y| ≤ B/g.L * Real.exp (-a*siteDist (g.index u) Y) := by
        rw [mul_comm (B/g.L), ← mul_div_assoc, le_div_iff₀ hL]
        have hb := (le_add_of_nonneg_left (abs_nonneg (g.P φ K u Y))).trans (hp u Y μ)
        simpa only [P, v, mul_comm] using hb
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul h₁ (CompactForce.chord_dist hV _ _) (norm_nonneg _)
        (by positivity)).trans ?_
      have hn : 0 ≤ B * τ / g.L * Real.exp (-a*siteDist (g.index u) Y) := by positivity
      ring_nf at hn ⊢
      linarith
    _ ≤ C*τ/g.L := by
      rw [← Finset.mul_sum]
      have hb := hsum g.coarse (g.index u)
      simp only [pow_one] at hb
      calc
        _ ≤ (B * τ / g.L) * C₀ := mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ _ := by
          dsimp only [C]
          have hn : 0 ≤ τ * C₀ / g.L := by positivity
          ring_nf at hn ⊢
          linarith


/-- Both normalization and its differential are Lipschitz on any bounded annulus
with positive inner radius. -/
theorem normalized_prediction_bounds (n : ℕ) {b : ℝ} (hb : 0 < b) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ z : Amb n, b ≤ ‖z‖ → ‖z‖ ≤ B → ‖fderiv ℝ hat z‖ ≤ C) ∧
      ∀ z w : Amb n, b ≤ ‖z‖ → ‖z‖ ≤ B → b ≤ ‖w‖ → ‖w‖ ≤ B →
        ‖hat z - hat w‖ ≤ C * ‖z-w‖ ∧
        ‖fderiv ℝ hat z - fderiv ℝ hat w‖ ≤ C * ‖z-w‖ := by
  let S := Metric.closedBall (0 : Amb n) B ∩ {z : Amb n | b ≤ ‖z‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hne (z : Amb n) (hz : z ∈ S) : z ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (hb.trans_le hz.2))
  have hdc (z : Amb n) (hz : z ∈ S) : ContDiffAt ℝ 1 (fderiv ℝ hat) z :=
    (CompactMinimumComparison.hat_smooth (hne z hz)).fderiv_right (by decide)
  have hc (z : Amb n) (hz : z ∈ S) : ContDiffAt ℝ 1 hat z :=
    (CompactMinimumComparison.hat_smooth (hne z hz)).of_le (by decide)
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn
    (fun z hz => (hdc z hz).continuousAt.continuousWithinAt)
  have hlip {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Amb n → F}
      (hf : ∀ z ∈ S, ContDiffAt ℝ 1 f z) : ∃ K, LipschitzOnWith K f S := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    intro z hz
    obtain ⟨K, t, ht, hK⟩ := (hf z hz).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨K, hK⟩ := hlip hc
  obtain ⟨K', hK'⟩ := hlip hdc
  let C := 1 + max 0 D + (K : ℝ) + (K' : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hm (z : Amb n) (hz : b ≤ ‖z‖) (hB : ‖z‖ ≤ B) : z ∈ S :=
    ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hB, hz⟩
  refine ⟨C, hC, fun z hz hz' => (hD z (hm z hz hz')).trans ?_, ?_⟩
  · dsimp [C]
    linarith [le_max_right (0 : ℝ) D, NNReal.coe_nonneg K, NNReal.coe_nonneg K']
  · intro z w hz hz' hw hw'
    have h₁ := hK.dist_le_mul z (hm z hz hz') w (hm w hw hw')
    have h₂ := hK'.dist_le_mul z (hm z hz hz') w (hm w hw hw')
    simp only [dist_eq_norm] at h₁ h₂
    constructor
    · have hle : (K : ℝ) ≤ C := by
        dsimp [C]
        linarith [NNReal.coe_nonneg K', le_max_left (0 : ℝ) D]
      exact h₁.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    · have hle : (K' : ℝ) ≤ C := by
        dsimp [C]
        linarith [NNReal.coe_nonneg K, le_max_left (0 : ℝ) D]
      exact h₂.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))


private theorem prediction_entry_bound {g : Grid} {φ K a B}
    (hP : g.PredictionBound φ K a B) (x : g.X) (Y : g.Y) :
    |g.P φ K x Y| ≤ B * Real.exp (-a * siteDist (g.index x) Y) :=
  (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg g.L) (abs_nonneg
      (g.P φ K (x + step g.fine g.fine 0) Y - g.P φ K x Y)))).trans (hP x Y 0)

private theorem prediction_norm_bound {n : ℕ} {g : Grid} {φ K a B}
    (ha : 0 < a) (hB : 0 ≤ B) (hP : g.PredictionBound φ K a B)
    (V : Config g.Y n) (x : g.X) :
    ‖g.predict φ K V x‖ ≤ B * DriftHighPrediction.latticeExpSum a := by
  apply (norm_sum_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs, show ∀ Y, ‖(V Y : Amb n)‖ = 1 from fun _ => by simp,
    mul_one]
  exact (Finset.sum_le_sum (fun Y _ => prediction_entry_bound hP x Y)).trans
    (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (CompactMinimumTools.site_exp_mass ha g.coarse (g.index x)) hB)


private theorem prediction_jet_formula {n : ℕ} {g : Grid} {φ K}
    (V : Config g.Y n) (x : g.X) (Y : g.Y) (v : Amb n)
    (hp : g.predict φ K V x ≠ 0) :
    jet (fun V' => g.T φ K V' x) V ![Y] ![v] =
      g.P φ K x Y • fderiv ℝ hat (g.predict φ K V x) (fderiv ℝ hat (V Y : Amb n) v) := by
  classical
  let p : g.Y → Amb n := fun Z => V Z
  let S (u : g.Y → Amb n) := ∑ Z, g.P φ K x Z • hat (u Z)
  have hhat (Z : g.Y) : (V Z : Amb n) ≠ 0 :=
    norm_ne_zero_iff.mp (by simp)
  have hnear : ∀ᶠ u in nhds p, ∀ Z, u Z ≠ 0 := by
    rw [Filter.eventually_all]
    intro Z
    exact (continuous_apply Z).continuousAt.eventually_ne (hhat Z)
  have hEq : normalizedExtension (fun V' => g.T φ K V' x) =ᶠ[nhds p] (hat ∘ S) := by
    filter_upwards [hnear] with u hu
    rw [normalizedExtension, dite_eq_left hu]
    rfl
  have hS : S p = g.predict φ K V x := by simp [S, p, Grid.predict, hat]
  have hd (Z : g.Y) : HasFDerivAt (fun u : g.Y → Amb n => g.P φ K x Z • hat (u Z))
      (g.P φ K x Z • (fderiv ℝ hat (V Z : Amb n)).comp (ContinuousLinearMap.proj Z)) p := by
    have hdiff := (CompactMinimumComparison.hat_smooth (hhat Z)).differentiableAt (by simp)
    let L : (g.Y → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj Z
    exact (hdiff.hasFDerivAt.comp p L.hasFDerivAt).const_smul (g.P φ K x Z)
  have hS' := HasFDerivAt.fun_sum (fun Z (_ : Z ∈ Finset.univ) => hd Z)
  have hdiff := (CompactMinimumComparison.hat_smooth (hS.symm ▸ hp)).differentiableAt (by simp)
  have hd' := (hdiff.hasFDerivAt.comp p hS').fderiv
  unfold jet
  rw [iteratedFDeriv_one_apply]
  change fderiv ℝ _ p (Pi.single Y v) = _
  rw [hEq.fderiv_eq, hd']
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single Y]
  · rw [Pi.single_eq_same, hS, map_smul]
  · intro Z _ hn
    simp [Pi.single_eq_of_ne hn]
  · simp


private theorem norm_smul_operator_difference {n : ℕ} (s t : ℝ)
    (P Q : Amb n →L[ℝ] Amb n) (w : Amb n) :
    ‖t • Q w - s • P w‖ ≤ |t-s| * (‖Q‖ * ‖w‖) + |s| * (‖Q-P‖ * ‖w‖) := by
  have he : t • Q w - s • P w = (t-s) • Q w + s • ((Q-P) w) := by
    simp only [sub_apply, sub_smul, smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (Q.le_opNorm w) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((Q-P).le_opNorm w) (abs_nonneg _))

/-- Bounds for the first derivative of the normalized prediction, including the
fine difference between two sites, with constants uniform in the block side. -/
theorem normalized_prediction_jet_difference (n : ℕ) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid), g.Legal → ∀ φ K,
      (∀ x, ∑ Y, g.P φ K x Y = 1) → g.PredictionBound φ K a B →
      ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 → ∀ V : Config g.Y n, (∀ e, chord V e ≤ τ) →
      (∀ x, 3/4 ≤ ‖g.predict φ K V x‖) →
      (∀ x y, ‖g.T φ K V y - g.T φ K V x‖ ≤ C * τ / g.L * siteDist x y) ∧
      ∀ x y Y (v : Amb n), ‖v‖ ≤ 1 →
        let J x := jet (fun V' => g.T φ K V' x) V ![Y] ![v]
        ‖J x‖ ≤ C * Real.exp (-a * siteDist (g.index x) Y) ∧
        ‖J y - J x‖ ≤ C / g.L * siteDist x y *
          Real.exp (a*siteDist x y/g.L - a*siteDist (g.index x) Y) := by
  let Bmax := max 1 (B * DriftHighPrediction.latticeExpSum a)
  obtain ⟨H, hH, hf, hdiff⟩ :=
    normalized_prediction_bounds n (b := 3/4) (by norm_num) Bmax
  obtain ⟨A, hA, hraw⟩ := prediction_chord_difference (n := n) ha hB.le
  let C := 1 + H*A + B*H^2 + B*H^2 * (Real.exp (2*a) + A)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro g hg φ K hrow hP τ hτ hτ₁ V hV hlower
  let p := g.predict φ K V
  have hL : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have hu (x : g.X) : ‖p x‖ ≤ Bmax :=
    (prediction_norm_bound ha hB.le hP V x).trans (le_max_right _ _)
  have hn (x : g.X) : p x ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt ((by norm_num : (0 : ℝ) < 3/4).trans_le (hlower x)))
  have hraw' (x y : g.X) := hraw g hg φ K hrow hP hτ V hV x y
  have hterm : 0 ≤ B*H^2 * (Real.exp (2*a) + A) := by positivity
  have hBH : 0 ≤ B*H^2 := by positivity
  have hHA : 0 ≤ H*A := by positivity
  have hCd : H*A ≤ C := by dsimp [C]; linarith
  have hCb : B*H^2 ≤ C := by dsimp [C]; linarith
  have hCc : B*H^2 * (Real.exp (2*a) + A) ≤ C := by dsimp [C]; linarith
  constructor
  · intro x y
    change ‖hat (p y) - hat (p x)‖ ≤ _
    refine (hdiff _ _ (hlower y) (hu y) (hlower x) (hu x)).1.trans ?_
    calc
      _ ≤ H * (A * τ / g.L * siteDist x y) := mul_le_mul_of_nonneg_left (hraw' x y) hH.le
      _ = H*A * (τ/g.L * siteDist x y) := by ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right hCd (by positivity)).trans_eq
        ring
  · intro x y Y v hv
    dsimp only
    rw [prediction_jet_formula V x Y v (hn x), prediction_jet_formula V y Y v (hn y)]
    let w := fderiv ℝ hat (V Y : Amb n) v
    have hw : ‖w‖ ≤ H := by
      have hb : ‖(V Y : Amb n)‖ = 1 := by simp
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hf _ (by rw [hb]; norm_num) (by rw [hb]; exact le_max_left _ _)) hv
          (norm_nonneg _) hH.le)).trans_eq (mul_one _)
    let weight := Real.exp (-a*siteDist (g.index x) Y)
    have hentry : |g.P φ K x Y| ≤ B * weight := prediction_entry_bound hP x Y
    have hoperator (u : g.X) : ‖fderiv ℝ hat (p u)‖ ≤ H := hf _ (hlower u) (hu u)
    have hd := (hdiff _ _ (hlower y) (hu y) (hlower x) (hu x)).2
    have hd' : ‖fderiv ℝ hat (p y) - fderiv ℝ hat (p x)‖ ≤
        H * (A * τ / g.L * siteDist x y) := hd.trans
      (mul_le_mul_of_nonneg_left (hraw' x y) hH.le)
    constructor
    · change ‖g.P φ K x Y • fderiv ℝ hat (p x) w‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (B * weight) * (H*H) := mul_le_mul hentry
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hoperator x) hw (norm_nonneg _) hH.le))
          (norm_nonneg _) (by dsimp [weight]; positivity)
        _ = B*H^2 * weight := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCb (Real.exp_nonneg _)
    · change ‖g.P φ K y Y • fderiv ℝ hat (p y) w -
        g.P φ K x Y • fderiv ℝ hat (p x) w‖ ≤ _
      let F := (siteDist x y : ℝ) / g.L
      let W := Real.exp (a * F - a*siteDist (g.index x) Y)
      have hW : weight ≤ W := Real.exp_le_exp.mpr (by
        dsimp [F]
        nlinarith [show 0 ≤ a * ((siteDist x y : ℝ) / g.L) by positivity])
      have hP' : |g.P φ K y Y - g.P φ K x Y| ≤ B * F * Real.exp (2*a) * W := by
        refine (prediction_difference hg ha.le hB.le hP x y Y).trans_eq ?_
        dsimp only [F, W]
        rw [mul_assoc (B * (_ / (g.L : ℝ))) _ _, ← Real.exp_add]
        congr 1 <;> ring_nf
      refine (norm_smul_operator_difference _ _ _ _ w).trans ?_
      calc
        _ ≤ B * F * Real.exp (2*a) * W * (H*H) +
            B * W * (H * (A * τ / g.L * siteDist x y) * H) := by
          apply add_le_add
          · exact mul_le_mul hP' (mul_le_mul (hoperator y) hw (norm_nonneg _) hH.le)
              (by positivity) (by dsimp [F, W]; positivity)
          · exact mul_le_mul (hentry.trans (mul_le_mul_of_nonneg_left hW hB.le))
              (mul_le_mul hd' hw (norm_nonneg _) (by positivity))
              (by positivity) (by dsimp [W]; positivity)
        _ = B*H^2 * (Real.exp (2*a) + A*τ) * (F*W) := by dsimp [F]; ring
        _ ≤ B*H^2 * (Real.exp (2*a) + A) * (F*W) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left hτ₁ hA.le).trans_eq (mul_one A)
        _ ≤ C * (F*W) := mul_le_mul_of_nonneg_right hCc (by dsimp [F, W]; positivity)
        _ = _ := by dsimp only [F, W]; ring_nf


end SigmaModel.RegularSizeEstimate

