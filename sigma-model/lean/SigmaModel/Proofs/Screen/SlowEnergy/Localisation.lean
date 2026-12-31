module

public import SigmaModel.Proofs.Screen.SlowEnergy.LabelCutoff
public import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex

/-!
# Localisation of the minimum pair for ScreenSlowEnergy and ScreenSmallEnergy

The weak normal equations L5752–L5755 and the label cutoff inequality L5786–L5792.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenEnergy

open FormCalc Bg

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem mixed_product_bound {sx sy d k rx ry a b : ℝ}
    (hsx : 0 ≤ sx) (hsy : 0 ≤ sy) (hkx : 0 ≤ k * rx) (hky : 0 ≤ k * ry)
    (hx : sx * |d| ≤ k * rx) (hy : sy * |d| ≤ k * ry) :
    sx * sy * (d ^ 2 * (a * b)) ≤
      (k ^ 2 * rx ^ 2 * a ^ 2 + k ^ 2 * ry ^ 2 * b ^ 2) / 2 := by
  have h (s r t : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ k * r) (hlt : s * |d| ≤ k * r) :
      (s * d * t) ^ 2 ≤ k ^ 2 * r ^ 2 * t ^ 2 := by
    have hl : (s * |d|) ^ 2 ≤ (k * r) ^ 2 := by gcongr
    rw [mul_pow, mul_pow, ← mul_pow, ← sq_abs (s * d), abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right (by simpa only [mul_pow] using hl) (sq_nonneg t)
  have ha := h sx rx a hsx hkx hx
  have hb := h sy ry b hsy hky hy
  have he := sq_nonneg (sx * d * a - sy * d * b)
  nlinarith only [ha, hb, he]

private theorem edgeIntegral_le {ν : Measure (Config ι n)} {p : ℕ}
    (V : FormSp ℝ ν (p + 1)) (Φ : (Fin (p + 1) → ι) → ℝ) (x y : ι)
    (sx sy k rx ry : ℝ) (hsx : 0 ≤ sx) (hsy : 0 ≤ sy) (hkx : 0 ≤ k * rx) (hky : 0 ≤ k * ry)
    (hx : ∀ l, sx * |cutoffDiff Φ x y l| ≤ k * rx)
    (hy : ∀ l, sy * |cutoffDiff Φ x y l| ≤ k * ry) :
    sx * sy * (∫ q, ∑ i : Fin n, ∑ I : Idx ι n p,
      cutoffDiff Φ x y (labels I) ^ 2 *
        (V.val q (Fin.cons (x, i) I) * V.val q (Fin.cons (y, i) I)) ∂ν) ≤
      k ^ 2 / 2 * (rx ^ 2 * siteEnergy V x + ry ^ 2 * siteEnergy V y) := by
  let X (q : Config ι n) (i : Fin n) (I : Idx ι n p) := V.val q (Fin.cons (x, i) I)
  let Y (q : Config ι n) (i : Fin n) (I : Idx ι n p) := V.val q (Fin.cons (y, i) I)
  have hX (i : Fin n) (I : Idx ι n p) := coordMemLp V (Fin.cons (x, i) I)
  have hY (i : Fin n) (I : Idx ι n p) := coordMemLp V (Fin.cons (y, i) I)
  have hA z (r : ℝ) :
      Integrable (fun q => r ^ 2 * ∑ i : Fin n, ∑ I : Idx ι n p,
        (V.val q (Fin.cons (z, i) I)) ^ 2) ν :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun I _ =>
      (coordMemLp V (Fin.cons (z, i) I)).integrable_sq).const_mul _
  have hM : Integrable (fun q => ∑ i : Fin n, ∑ I : Idx ι n p,
      cutoffDiff Φ x y (labels I) ^ 2 * (X q i I * Y q i I)) ν :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun I _ =>
      ((hX i I).integrable_mul (hY i I)).const_mul _
  simp only [siteEnergy, Real.norm_eq_abs, sq_abs, ← integral_const_mul]
  rw [← integral_add (hA x rx) (hA y ry), ← integral_const_mul]
  refine integral_mono_ae (hM.const_mul _) (((hA x rx).add (hA y ry)).const_mul _) ?_
  filter_upwards [] with q
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun I _ => ?_
  have h := mixed_product_bound hsx hsy hkx hky (hx (labels I)) (hy (labels I))
    (a := X q i I) (b := Y q i I)
  dsimp only [X, Y] at h
  convert h using 1
  ring

/-- Bounding cutoff differences at both endpoints controls the ordered-bond error. -/
theorem cutoffError_le {ν : Measure (Config ι n)} {p : ℕ} (hp : p ≤ 1)
    {β : ℝ} (hβ : 0 < β) (c : ι → ι → ℝ) (s r : ι → ℝ) (k : ℝ)
    (hc : ∀ x y, 0 ≤ c x y) (hsymm : ∀ x y, c x y = c y x)
    (hrow : ∀ x, ∑ y, c x y ≤ 4) (hs : ∀ x, 0 ≤ s x) (hr : ∀ x, 0 ≤ k * r x)
    (Φ : (Fin (p + 1) → ι) → ℝ) (V : FormSp ℝ ν (p + 1))
    (hd : ∀ x y, c x y ≠ 0 → ∀ l, s x * |cutoffDiff Φ x y l| ≤ k * r x) :
    cutoffError β c (fun x => s x / √β) Φ V ≤
      4 * k ^ 2 * ∑ x, r x ^ 2 * siteEnergy V x := by
  let e (x : ι) := r x ^ 2 * siteEnergy V x
  have he (x : ι) : 0 ≤ e x := mul_nonneg (sq_nonneg _) (siteEnergy_nonneg V x)
  have hβs : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hw (x y : ι) : β * c x y * (s x / √β) * (s y / √β) = c x y * (s x * s y) := by
    field_simp
    rw [Real.sq_sqrt hβ.le]
    ring
  unfold cutoffError
  simp only [hw, RCLike.re_to_real, starRingEnd_apply, star_trivial]
  have hb :
      (∑ x, ∑ y, c x y * (s x * s y) *
        (∫ q, ∑ i : Fin n, ∑ I : Idx ι n p, cutoffDiff Φ x y (labels I) ^ 2 *
          (V.val q (Fin.cons (x, i) I) * V.val q (Fin.cons (y, i) I)) ∂ν)) ≤
        ∑ x, ∑ y, k ^ 2 / 2 * (c x y * (e x + e y)) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hz : c x y = 0
    · simp [hz]
    have hy (l : Fin p → ι) : s y * |cutoffDiff Φ x y l| ≤ k * r y := by
      have hd' := hd y x (hsymm x y ▸ hz) l
      rw [show cutoffDiff Φ y x l = -cutoffDiff Φ x y l by unfold cutoffDiff; ring,
        abs_neg] at hd'
      exact hd'
    have h := mul_le_mul_of_nonneg_left
      (edgeIntegral_le V Φ x y (s x) (s y) k (r x) (r y)
        (hs x) (hs y) (hr x) (hr y) (hd x y hz) hy) (hc x y)
    convert h using 1 <;> ring
  simp_rw [← Finset.mul_sum] at hb
  have hbound := mul_le_mul_of_nonneg_left (bond_sum_le c e hc hsymm hrow he)
    (show 0 ≤ k ^ 2 / 2 by positivity)
  have hp' : ((p + 1 : ℕ) : ℝ) / 2 ≤ 1 := by
    have h : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    push_cast
    linarith
  have he' : 0 ≤ ∑ x, e x := Finset.sum_nonneg fun x _ => he x
  calc
    _ ≤ ((p + 1 : ℕ) : ℝ) / 2 * (k ^ 2 / 2 * (8 * ∑ x, e x)) :=
      mul_le_mul_of_nonneg_left (hb.trans hbound) (by positivity)
    _ ≤ 1 * (k ^ 2 / 2 * (8 * ∑ x, e x)) :=
      mul_le_mul_of_nonneg_right hp' (by positivity)
    _ = _ := by ring

variable {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

/-- The one-form divergence of the residual pair agrees with that of the source. -/
private theorem residual_divergence (w : ι → ℝ) {V Y : FormSp ℝ ν 1}
    {T : FormSp ℝ ν 2} {S : FormSp ℝ ν 0}
    (hV : GraphAdjoint (extGraph ℝ ν w 0) V S)
    (hT : GraphAdjoint (extGraph ℝ ν w 1) T (V - Y)) :
    GraphAdjoint (extGraph ℝ ν w 0) Y S := by
  have h := (ExtGraphComplex.proof ℝ ι n 0 ν w).2 T (V - Y) hT
  intro v hv
  have h₁ := hV v hv
  have h₂ := h v hv
  simp only [inner_sub_left, inner_zero_left] at h₂
  linarith only [h₁, h₂]

omit [IsFiniteMeasure ν] in
private theorem normal_one (w : ι → ℝ) {V Y Y₂ G : FormSp ℝ ν 1}
    {T T₂ : FormSp ℝ ν 2} {S S₂ : FormSp ℝ ν 0}
    (hT : GraphAdjoint (extGraph ℝ ν w 1) T (V - Y))
    (hS : WithLp.toLp 2 (S, G) ∈ extGraph ℝ ν w 0)
    (hS₂ : GraphAdjoint (extGraph ℝ ν w 0) Y₂ S₂)
    (hT₂ : WithLp.toLp 2 (Y₂, T₂) ∈ extGraph ℝ ν w 1) :
    ⟪Y₂, Y⟫_ℝ + (⟪S₂, S⟫_ℝ + ⟪T₂, T⟫_ℝ) = ⟪Y₂, V⟫_ℝ + ⟪Y₂, G⟫_ℝ := by
  have ha := hS₂ _ hS
  have hb := hT _ hT₂
  change ⟪S₂, S⟫_ℝ = ⟪Y₂, G⟫_ℝ at ha
  change ⟪V - Y, Y₂⟫_ℝ = ⟪T, T₂⟫_ℝ at hb
  rw [← real_inner_comm (V - Y) Y₂, ← real_inner_comm T T₂, inner_sub_right] at hb
  linarith

omit [IsFiniteMeasure ν] in
private theorem normal_two (w : ι → ℝ) {V Y F₂ : FormSp ℝ ν 1}
    {T T₂ : FormSp ℝ ν 2} {Z₂ : FormSp ℝ ν 3}
    (hY : WithLp.toLp 2 (Y, T) ∈ extGraph ℝ ν w 1)
    (hT₂ : GraphAdjoint (extGraph ℝ ν w 1) T₂ F₂)
    :
    ⟪T₂, T⟫_ℝ + (⟪F₂, V - Y⟫_ℝ + ⟪Z₂, (0 : FormSp ℝ ν 3)⟫_ℝ) =
      ⟪F₂, V⟫_ℝ := by
  have h₂ := hT₂ _ hY
  change ⟪F₂, Y⟫_ℝ = ⟪T₂, T⟫_ℝ at h₂
  rw [inner_zero_right, inner_sub_right, h₂]
  ring

end

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- A label multiplier is unique as an L² class. -/
theorem eq_of_labelMul {ν : Measure (Config ι n)} {p : ℕ}
    {Φ : (Fin p → ι) → ℝ} {V A B : FormSp ℝ ν p}
    (hA : IsLabelMul Φ V A) (hB : IsLabelMul Φ V B) : A = B := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hA, hB] with q ha hb
  exact WithLp.ofLp_injective 2 (funext fun I => (ha I).trans (hb I).symm)

/-- The site multiplier in degree one. -/
def cutOne {ν : Measure (Config ι n)} (φ : ι → ℝ) (V : FormSp ℝ ν 1) : FormSp ℝ ν 1 :=
  labelMul (fun l => φ (l 0)) (cutoffOne_perm φ) V

/-- The squared degree-two multiplier is the mean of the squared site cutoffs. -/
def cutTwoSq {ν : Measure (Config ι n)} (φ : ι → ℝ) (T : FormSp ℝ ν 2) : FormSp ℝ ν 2 :=
  labelMul (fun l => cutoffTwo φ l ^ 2) (fun σ l => by rw [cutoffTwo_perm φ σ l]) T

theorem cutOne_ae {ν : Measure (Config ι n)} (φ : ι → ℝ) (V : FormSp ℝ ν 1) :
    IsLabelMul (fun l => φ (l 0)) V (cutOne φ V) :=
  labelMul_ae _ _ _

theorem cutTwoSq_ae {ν : Measure (Config ι n)} (φ : ι → ℝ) (T : FormSp ℝ ν 2) :
    IsLabelMul (fun l => cutoffTwo φ l ^ 2) T (cutTwoSq φ T) :=
  labelMul_ae _ _ _

private theorem cutOne_sq_inner {ν : Measure (Config ι n)} (φ : ι → ℝ)
    (V W : FormSp ℝ ν 1) :
    ⟪cutOne (fun x => φ x ^ 2) V, W⟫_ℝ = ⟪cutOne φ V, cutOne φ W⟫_ℝ :=
  labelMul_sq_inner _ _ _ _

private theorem cutTwoSq_inner {ν : Measure (Config ι n)} (φ : ι → ℝ)
    (T D : FormSp ℝ ν 2) :
    ⟪cutTwoSq φ T, D⟫_ℝ = ⟪T, cutTwoSq φ D⟫_ℝ := by
  calc
    _ = ⟪labelMul (cutoffTwo φ) (cutoffTwo_perm φ) T,
        labelMul (cutoffTwo φ) (cutoffTwo_perm φ) D⟫_ℝ :=
      labelMul_sq_inner _ _ _ _
    _ = ⟪cutTwoSq φ D, T⟫_ℝ :=
      (real_inner_comm _ _).trans (labelMul_sq_inner _ _ _ _).symm
    _ = _ := real_inner_comm _ _

/-- IMS with the source term after moving the diagonal derivative back to degree one. -/
theorem pair_localisation (hloc : LocalisationPair.Stmt) (hn : 2 ≤ n)
    {β : ℝ} {c : ι → ι → ℝ} {g : ι → Amb n} {K : (ι → Amb n) → ℝ} {P : Set ι}
    {s : ι → ℝ} (data : IsScoreData β c g K P (fun _ => 0) s)
    (hrow : ∀ x, ∑ y, c x y ≤ 4)
    (φ r : ι → ℝ) (k : ℝ) (hP : ∀ x ∈ P, ∀ y ∈ P, φ x = φ y)
    (hr : ∀ x, 0 ≤ k * r x)
    (hdiff : ∀ x y, c x y ≠ 0 → s x * |φ x - φ y| ≤ k * r x) :
    let ν := scoreLaw β c g K
    let w := fun x => s x / √β
    ∀ [IsFiniteMeasure ν] (V G : FormSp ℝ ν 1) (D : FormSp ℝ ν 2) (S : FormSp ℝ ν 0),
      GraphAdjoint (extGraph ℝ ν w 0) V S →
      WithLp.toLp 2 (S, G) ∈ extGraph ℝ ν w 0 →
      WithLp.toLp 2 (V, D) ∈ extGraph ℝ ν w 1 →
      WithLp.toLp 2 (cutOne (fun x => φ x ^ 2) V, cutTwoSq φ D) ∈ extGraph ℝ ν w 1 →
      let Y := (minPair (extGraph ℝ ν w 1) V).fst
      (∑ x, φ x ^ 2 * labelCost w V x) ≤
        ‖cutOne φ V‖ ^ 2 + ⟪cutOne φ Y, cutOne φ G⟫_ℝ +
          4 * k ^ 2 * ∑ x, r x ^ 2 * labelCost w V x := by
  dsimp only [scoreLaw]
  intro _ V G D S hv hs hvd htest
  let ν := expLaw (fun u => pairPotential β c g u + K u)
  let w := fun x => s x / √β
  let M := minPair (extGraph ℝ ν w 1) V
  let Y := M.fst
  let T := M.snd
  have hw (x : ι) : w x ≠ 0 :=
    (div_pos (data.speed_pos x) (Real.sqrt_pos.mpr data.beta_pos)).ne'
  have hres := (MinPairResidual.proof ℝ _ _ (extGraph ℝ ν w 1) V).1
  have hY : WithLp.toLp 2 (Y, T) ∈ extGraph ℝ ν w 1 := by
    simpa only [RCLike.ofReal_one, one_smul] using hres.1
  have hT : GraphAdjoint (extGraph ℝ ν w 1) T (V - Y) := hres.2
  have hYS := residual_divergence w hv hT
  have hT0 := (ExtGraphComplex.proof ℝ ι n 1 ν w).1 Y T hY
  let p₁ : (Fin 1 → ι) → ℝ := fun l => φ (l 0)
  let p₂ := cutoffTwo φ
  have hc₁ (x) (hx : x ∈ P) (y) (hy : y ∈ P) (l : Fin 0 → ι) :
      cutoffDiff p₁ x y l = 0 := by
    simp only [cutoffDiff, p₁, Fin.cons_zero, hP x hx y hy, sub_self]
  have hc₂ (x) (hx : x ∈ P) (y) (hy : y ∈ P) (l : Fin 1 → ι) :
      cutoffDiff p₂ x y l = 0 := by
    have h := cutoffTwo_diff_le φ x y l
    rw [hP x hx y hy, sub_self, abs_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  let Y₂ := cutOne (fun x => φ x ^ 2) Y
  let T₂ := cutTwoSq φ T
  obtain ⟨f₁, f₂, D₁, D₂, -, -, hf₂, hD₂, he₁⟩ :=
    hloc ℝ ι n 0 hn β c g K P data.bond_symm data.weight_smooth data.weight_local
      w hw p₁ (cutoffOne_perm φ) hc₁ Y (cutOne φ Y) Y₂ S T hYS hY
      (cutOne_ae φ Y) (cutOne_ae (fun x => φ x ^ 2) Y)
  obtain ⟨F₁, F₂, Z₁, Z₂, -, -, hF₂, -, he₂⟩ :=
    hloc ℝ ι n 1 hn β c g K P data.bond_symm data.weight_smooth data.weight_local
      w hw p₂ (cutoffTwo_perm φ) hc₂ T (labelMul p₂ (cutoffTwo_perm φ) T) T₂ (V - Y) 0
      hT hT0 (labelMul_ae p₂ (cutoffTwo_perm φ) T) (cutTwoSq_ae φ T)
  have e₁ := normal_one w hT hs hf₂ hD₂
  have e₂ := normal_two w (V := V) (Z₂ := Z₂) hY hF₂
  have e₃ : ⟪F₂, V⟫_ℝ = ⟪cutOne (fun x => φ x ^ 2) V, V - Y⟫_ℝ := by
    have a := hF₂ _ hvd
    have b := hT _ htest
    change ⟪F₂, V⟫_ℝ = ⟪T₂, D⟫_ℝ at a
    change ⟪V - Y, cutOne (fun x => φ x ^ 2) V⟫_ℝ = ⟪T, cutTwoSq φ D⟫_ℝ at b
    rw [a, show T₂ = cutTwoSq φ T from rfl, cutTwoSq_inner, ← b]
    exact real_inner_comm _ _
  have e₄ :
      ⟪Y₂, V⟫_ℝ + ⟪cutOne (fun x => φ x ^ 2) V, V - Y⟫_ℝ = ‖cutOne φ V‖ ^ 2 := by
    change ⟪cutOne (fun x => φ x ^ 2) Y, V⟫_ℝ + _ = _
    rw [inner_sub_right, cutOne_sq_inner, cutOne_sq_inner, cutOne_sq_inner,
      ← real_inner_comm (cutOne φ Y) (cutOne φ V), real_inner_self_eq_norm_sq]
    ring
  have ec₁ := cutoffError_le (by decide : 0 ≤ 1) data.beta_pos c s r k
    data.bond_nonneg data.bond_symm hrow (fun x => (data.speed_pos x).le) hr p₁ Y
    (fun x y h l => by simpa only [cutoffDiff, p₁, Fin.cons_zero] using hdiff x y h)
  have ec₂ := cutoffError_le (by decide : 1 ≤ 1) data.beta_pos c s r k
    data.bond_nonneg data.bond_symm hrow (fun x => (data.speed_pos x).le) hr p₂ T
    (fun x y h l => (mul_le_mul_of_nonneg_left (cutoffTwo_diff_le φ x y l)
      (data.speed_pos x).le).trans (hdiff x y h))
  simp only [RCLike.re_to_real, w] at he₁ he₂
  have h₁ : ⟪Y₂, Y⟫_ℝ = ∑ x, φ x ^ 2 * siteEnergy Y x := by
    change ⟪cutOne (fun x => φ x ^ 2) Y, Y⟫_ℝ = _
    rw [cutOne_sq_inner, real_inner_self_eq_norm_sq]
    exact cutoffOne_norm_sq φ Y
  have h₂ : ⟪T₂, T⟫_ℝ = ∑ x, φ x ^ 2 * siteEnergy T x := by
    change ⟪cutTwoSq φ T, T⟫_ℝ = _
    unfold cutTwoSq
    rw [labelMul_sq_inner (cutoffTwo φ) (cutoffTwo_perm φ), real_inner_self_eq_norm_sq,
      cutoffTwo_norm_sq]
  have hg : ⟪Y₂, G⟫_ℝ = ⟪cutOne φ Y, cutOne φ G⟫_ℝ := cutOne_sq_inner φ Y G
  change (∑ x, φ x ^ 2 * (siteEnergy Y x + siteEnergy T x)) ≤
    ‖cutOne φ V‖ ^ 2 + ⟪cutOne φ Y, cutOne φ G⟫_ℝ +
      4 * k ^ 2 * ∑ x, r x ^ 2 * (siteEnergy Y x + siteEnergy T x)
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← h₁, ← h₂, ← hg, ← e₄]
  have hEy : ⟪Y₂, Y⟫_ℝ ≤
      ⟪Y₂, V⟫_ℝ + ⟪Y₂, G⟫_ℝ + 4 * k ^ 2 * ∑ x, r x ^ 2 * siteEnergy Y x := by
    calc
      _ ≤ ⟪Y₂, V⟫_ℝ + ⟪Y₂, G⟫_ℝ + cutoffError β c w p₁ Y := by
        rw [← e₁, he₁]
        linarith only [sq_nonneg ‖f₁‖, sq_nonneg ‖D₁‖]
      _ ≤ _ := add_le_add_right ec₁ _
  have hEt : ⟪T₂, T⟫_ℝ ≤
      ⟪cutOne (fun x => φ x ^ 2) V, V - Y⟫_ℝ + 4 * k ^ 2 * ∑ x, r x ^ 2 * siteEnergy T x := by
    calc
      _ ≤ ⟪F₂, V⟫_ℝ + cutoffError β c w p₂ T := by
        rw [← e₂, he₂]
        linarith only [sq_nonneg ‖F₁‖, sq_nonneg ‖Z₁‖]
      _ ≤ _ := e₃ ▸ add_le_add_right ec₂ ⟪F₂, V⟫_ℝ
  linarith only [hEy, hEt]

end

end SigmaModel.ScreenEnergy


