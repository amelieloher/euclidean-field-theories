module

public import SigmaModel.Proofs.Cal.RestrictedLipschitz.Kernel

/-!
# The bounds of the output density of one word

The density of the output of a word on the enlarged window is Lipschitz in the input, and it
vanishes unless the word is short. Used for `CalRestrictedLipschitz` (P2:L4803–4807).
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist SigmaModel.HistoryJointLaw
open scoped ENNReal

namespace SigmaModel.CalRestrictedLipschitz

variable {g : Grid} {n P : ℕ} [LinearOrder g.TestLabel] {C c₀ cPath : ℝ}
  {d : StepData g.X g.Y g.Y g.TestLabel n} {φ : ℝ → ℝ} {t : Tests}

private theorem triple_sub_le {a b c a' b' c' A B C' ea eb ec : ℝ} (ha : |a - a'| ≤ ea)
    (hb : |b - b'| ≤ eb) (hc : |c - c'| ≤ ec) (hb0 : 0 ≤ b) (hbB : b ≤ B) (hc0 : 0 ≤ c)
    (hcC : c ≤ C') (ha0 : 0 ≤ a') (haA : a' ≤ A) (hb0' : 0 ≤ b') (hbB' : b' ≤ B) :
    |a * b * c - a' * b' * c'| ≤ ea * B * C' + A * eb * C' + A * B * ec := by
  have h : a * b * c - a' * b' * c' =
      (a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c') := by ring
  have hea : 0 ≤ ea := (abs_nonneg _).trans ha
  have heb : 0 ≤ eb := (abs_nonneg _).trans hb
  have hB : 0 ≤ B := hb0.trans hbB
  have hA : 0 ≤ A := ha0.trans haA
  rw [h]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hc0]
    exact mul_le_mul (mul_le_mul ha hbB hb0 hea) hcC hc0 (mul_nonneg hea hB)
  · rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hc0]
    exact mul_le_mul (mul_le_mul haA hb (abs_nonneg _) hA) hcC hc0 (mul_nonneg hA heb)
  · rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0']
    exact mul_le_mul (mul_le_mul haA hbB' hb0' hA) hc (abs_nonneg _) (mul_nonneg hA hB)

private theorem quotient_sub_le {J J' Z Z' B A e : ℝ} (hJ : |J - J'| ≤ e) (hZ : |Z - Z'| ≤ e)
    (hA : 0 < A) (hZl : A⁻¹ ≤ Z) (hZl' : A⁻¹ ≤ Z') (hJ0 : 0 ≤ J') (hJB : J' ≤ B) :
    |J / Z - J' / Z'| ≤ e * A + B * e * A * A := by
  have hAi : 0 < A⁻¹ := inv_pos.mpr hA
  have hZ0 : 0 < Z := hAi.trans_le hZl
  have hZ0' : 0 < Z' := hAi.trans_le hZl'
  have he : 0 ≤ e := (abs_nonneg _).trans hJ
  have hB : 0 ≤ B := hJ0.trans hJB
  have h : J / Z - J' / Z' = (J - J') * Z⁻¹ + J' * (Z' - Z) * Z⁻¹ * Z'⁻¹ := by
    field_simp
    ring
  have hi : Z⁻¹ ≤ A := (inv_le_comm₀ hZ0 hA).mpr hZl
  have hi' : Z'⁻¹ ≤ A := (inv_le_comm₀ hZ0' hA).mpr hZl'
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hZ0)]
    exact mul_le_mul hJ hi (inv_pos.mpr hZ0).le he
  · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hJ0, abs_of_pos (inv_pos.mpr hZ0),
      abs_of_pos (inv_pos.mpr hZ0'), abs_sub_comm]
    exact mul_le_mul (mul_le_mul (mul_le_mul hJB hZ (abs_nonneg _) hB) hi (inv_pos.mpr hZ0).le
      (mul_nonneg hB he)) hi' (inv_pos.mpr hZ0').le
      (mul_nonneg (mul_nonneg hB he) hA.le)

/-- **The output density of a word of bounded length is Lipschitz in the input**, with a constant
which depends only on the listed numbers. -/
theorem exists_kern_lipschitz (n P : ℕ) (C Bmax N Mρ Lρ : ℝ) (NK Mn : ℕ) (hC : 1 ≤ C)
    (hB : 0 ≤ Bmax) (hN : 0 ≤ N) (hM : 1 ≤ Mρ) (hL : 0 ≤ Lρ) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (g : Grid) [LinearOrder g.TestLabel]
      (d : StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ) (t : Tests) (c₀ cPath : ℝ),
      StepFacts d φ t C c₀ cPath P → d.b ≤ Bmax → NoiseBounds n t d.b Mρ Lρ →
      ∀ (L : List (Attempt d.rules)) (F : Config g.X n ≃ Config g.X n)
        (G : Config g.X n → Config g.Y n ≃ Config g.Y n),
      (∀ q V, runState (q, V) L = (F q, G q V)) → L.length ≤ Mn →
      ∀ K : Finset g.Y, K.card ≤ NK → Inside d K N L →
      ∀ v v' : Config g.X n, v ∈ chart t.τ → v' ∈ chart t.τ → ∀ Δ : ℝ, 0 ≤ Δ →
      (∀ x, g.index x ∈ K → ‖(v x : Amb n) - v' x‖ ≤ Δ) →
      ∀ z, |kern d φ t K L F v z - kern d φ t K L F v' z| ≤ Cp * Δ := by
  set Gr := growth C N ^ Mn with hGr
  set Cm := C ^ Mn with hCm
  set A := areaBound C n ^ Mn with hAdef
  set e₀ := (Mn : ℝ) * Cm * (rate C Bmax N P * Gr * Gr) with he₀
  set Mp := Mρ ^ NK with hMp
  set eP := (NK : ℝ) * Mp * (Lρ * (2 + Gr * Gr)) with heP
  set eD := e₀ * A + Cm * e₀ * A * A with heD
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hg1 : 1 ≤ growth C N := one_le_growth hC0 hN
  have hGr1 : 1 ≤ Gr := one_le_pow₀ hg1
  have hGr0 : 0 ≤ Gr := zero_le_one.trans hGr1
  have hCm0 : 0 ≤ Cm := pow_nonneg hC0 _
  have hab : 1 ≤ areaBound C n := one_le_areaBound hC0 n
  have hA0 : 0 < A := pow_pos (zero_lt_one.trans_le hab) _
  have hrate : 0 ≤ rate C Bmax N P := by
    unfold rate
    positivity
  have he0 : 0 ≤ e₀ := by positivity
  have hMp0 : 0 ≤ Mp := pow_nonneg (zero_le_one.trans hM) _
  have heP0 : 0 ≤ eP := by positivity
  have heD0 : 0 ≤ eD := by positivity
  refine ⟨eP * Cm * (Cm * A) + Mp * e₀ * (Cm * A) + Mp * Cm * eD, by positivity, ?_⟩
  intro g _ d φ t c₀ cPath hf hb hq L F G hFG hlen K hK hin v v' hv hv' Δ hΔ hclose z
  have := productUnif_probability g.Y (n := n) (by have := hf.hn; omega)
  have hb0 : 0 ≤ d.b := zero_le_one.trans hf.prop.positive.2.1
  set m := L.length with hm
  have hgm : growth C N ^ m ≤ Gr := pow_le_pow_right₀ hg1 hlen
  have hgm0 : 0 ≤ growth C N ^ m := pow_nonneg (zero_le_one.trans hg1) _
  have hCm' : C ^ m ≤ Cm := pow_le_pow_right₀ hC hlen
  have hrate' : rate C d.b N P ≤ rate C Bmax N P := by
    unfold rate
    gcongr
  have hrate0 : 0 ≤ rate C d.b N P := by
    unfold rate
    positivity
  -- the two states before and after the run
  have hstart : Near d K Δ (v, z) (v', z) := by
    intro s hs
    rw [mem_coords] at hs
    cases s with
    | inl x =>
      refine hclose x ?_
      have : d.blockOf (.inl x) = g.index x := by
        change d.block x = g.index x
        rw [hf.block_eq.1]
      rwa [this] at hs
    | inr y => simpa [joinState] using hΔ
  have hrun := near_runState hf.hn hf.prop hf.smooth hN hΔ L hin hstart
  have hmid : ∀ w : Config g.Y n, Near d K (growth C N ^ m * Δ) (F v, w) (F v', w) := by
    intro w s hs
    cases s with
    | inl x =>
      have := hrun _ hs
      rw [hFG, hFG] at this
      exact this
    | inr y => simpa [joinState] using mul_nonneg hgm0 hΔ
  have hδ : 0 ≤ growth C N ^ m * Δ := mul_nonneg hgm0 hΔ
  -- densities and Jacobians
  have hbound : ∀ r : ℝ, 0 ≤ r → r ≤ rate C Bmax N P →
      (m : ℝ) * C ^ m * (r * (growth C N ^ m * Δ) * growth C N ^ m) ≤ e₀ * Δ := by
    intro r hr0 hr
    have h1 : r * (growth C N ^ m * Δ) * growth C N ^ m ≤ rate C Bmax N P * (Gr * Δ) * Gr :=
      mul_le_mul (mul_le_mul hr (mul_le_mul_of_nonneg_right hgm hΔ) hδ hrate) hgm hgm0
        (mul_nonneg hrate (mul_nonneg hGr0 hΔ))
    have h2 : (m : ℝ) * C ^ m ≤ Mn * Cm :=
      mul_le_mul (Nat.cast_le.mpr hlen) hCm' (pow_nonneg hC0 _) (Nat.cast_nonneg _)
    refine (mul_le_mul h2 h1 (mul_nonneg (mul_nonneg hr0 hδ) hgm0)
      (mul_nonneg (Nat.cast_nonneg _) hCm0)).trans_eq ?_
    rw [he₀]
    ring
  have hdens : ∀ w, |densList d L (F v, w) - densList d L (F v', w)| ≤ e₀ * Δ := fun w =>
    (densList_sub_le hf.hn hf.prop hf.smooth hN hδ L hin (hmid w)).trans
      (hbound _ hrate0 hrate')
  have hjac : ∀ w, |jacList d L (F v, w) - jacList d L (F v', w)| ≤ e₀ * Δ := fun w =>
    (jacList_sub_le hf.hn hf.prop hf.smooth hN hδ L hin (hmid w)).trans
      (hbound _ hrate0 hrate')
  have hjlow : ∀ r, A⁻¹ ≤ jacList d L r := by
    intro r
    refine le_trans ?_ (jacList_mem hf.hn hf.prop hf.smooth L r).1
    rw [inv_pow]
    exact inv_anti₀ (pow_pos (zero_lt_one.trans_le hab) _) (pow_le_pow_right₀ hab hlen)
  have hjup : ∀ r, jacList d L r ≤ Cm := fun r =>
    (jacList_mem hf.hn hf.prop hf.smooth L r).2.trans hCm'
  have hj0 : ∀ r, 0 ≤ jacList d L r := fun r => (inv_nonneg.mpr hA0.le).trans (hjlow r)
  have hji : ∀ q, Integrable (fun w => jacList d L (q, w)) (productUnif g.Y n) := fun q =>
    ((continuous_jacList hf.prop hf.smooth L).comp
      (Continuous.prodMk_right q)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hZlow : ∀ q, A⁻¹ ≤ ∫ w, jacList d L (q, w) ∂productUnif g.Y n := by
    intro q
    refine le_trans (by simp) (integral_mono (integrable_const A⁻¹) (hji q) fun w => hjlow _)
  have hZ : |(∫ w, jacList d L (F v, w) ∂productUnif g.Y n) -
      ∫ w, jacList d L (F v', w) ∂productUnif g.Y n| ≤ e₀ * Δ := by
    rw [← integral_sub (hji _) (hji _), ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C := e₀ * Δ)
      (Filter.Eventually.of_forall fun w => hjac w)).trans_eq (by simp)
  have hquot := quotient_sub_le (hjac z) hZ hA0 (hZlow (F v)) (hZlow (F v')) (hj0 _) (hjup _)
  have hquot' : |jacList d L (F v, z) / (∫ w, jacList d L (F v, w) ∂productUnif g.Y n) -
      jacList d L (F v', z) / (∫ w, jacList d L (F v', w) ∂productUnif g.Y n)| ≤ eD * Δ :=
    hquot.trans_eq (by rw [heD]; ring)
  have hdiv : ∀ q, 0 ≤ jacList d L (q, z) / (∫ w, jacList d L (q, w) ∂productUnif g.Y n) ∧
      jacList d L (q, z) / (∫ w, jacList d L (q, w) ∂productUnif g.Y n) ≤ Cm * A := by
    intro q
    have hZ0 := (inv_pos.mpr hA0).trans_le (hZlow q)
    refine ⟨div_nonneg (hj0 _) hZ0.le, ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul (hjup _) ((inv_le_comm₀ hZ0 hA0).mpr (hZlow q)) (inv_nonneg.mpr hZ0.le) hCm0
  -- the noise factors in `K`
  have hund : Near d K (growth C N ^ m * (growth C N ^ m * Δ))
      (undoList d L (F v, z)) (undoList d L (F v', z)) :=
    near_undoList hf.hn hf.prop hf.smooth hN hδ L hin (hmid z)
  set a : g.Y → ℝ := fun y =>
    noiseDens t d.b (centre g φ v y) ((undoList d L (F v, z)).2 y) with ha
  set a' : g.Y → ℝ := fun y =>
    noiseDens t d.b (centre g φ v' y) ((undoList d L (F v', z)).2 y) with ha'
  have hamem : ∀ y ∈ K, 0 ≤ a y ∧ a y ≤ Mρ := fun y _ => hq.mem _ (norm_centre hf hv y) _
  have hamem' : ∀ y ∈ K, 0 ≤ a' y ∧ a' y ≤ Mρ := fun y _ => hq.mem _ (norm_centre hf hv' y) _
  have hasub : ∀ y ∈ K, |a y - a' y| ≤ Lρ * (2 + Gr * Gr) * Δ := by
    intro y hy
    refine (hq.lip _ _ (norm_centre hf hv y) (norm_centre hf hv' y) _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL
    have h1 := centre_sub_le hf hv hv' y hΔ fun x hx => hclose x (hx ▸ hy)
    have h2 := hund _ (mem_coords_obs hf hy)
    have h3 : growth C N ^ m * (growth C N ^ m * Δ) ≤ Gr * Gr * Δ := by
      rw [mul_assoc]
      exact mul_le_mul hgm (mul_le_mul_of_nonneg_right hgm hΔ) hδ hGr0
    refine (add_le_add h1 (h2.trans h3)).trans_eq (by ring)
  have hprod : |∏ y ∈ K, a y - ∏ y ∈ K, a' y| ≤ eP * Δ := by
    refine (abs_prod_sub_prod_le K a a' hM (by positivity) hamem hamem' hasub).trans ?_
    have h1 : (K.card : ℝ) * Mρ ^ K.card ≤ NK * Mp :=
      mul_le_mul (Nat.cast_le.mpr hK) (pow_le_pow_right₀ hM hK)
        (pow_nonneg (zero_le_one.trans hM) _) (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [heP]
    ring
  have hpmem : ∀ b : g.Y → ℝ, (∀ y ∈ K, 0 ≤ b y ∧ b y ≤ Mρ) →
      0 ≤ ∏ y ∈ K, b y ∧ ∏ y ∈ K, b y ≤ Mp := by
    intro b hbm
    refine ⟨Finset.prod_nonneg fun y hy => (hbm y hy).1, ?_⟩
    refine (Finset.prod_le_prod₀ (fun y hy => (hbm y hy).1)
      fun y hy => (hbm y hy).2).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hM hK
  have hdm : ∀ q, 0 ≤ densList d L (q, z) ∧ densList d L (q, z) ≤ Cm := fun q =>
    ⟨(densList_mem hf.prop L _).1, (densList_mem hf.prop L _).2.trans hCm'⟩
  refine (triple_sub_le hprod (hdens z) hquot' (hdm _).1 (hdm _).2 (hdiv _).1 (hdiv _).2
    (hpmem a' hamem').1 (hpmem a' hamem').2 (hdm _).1 (hdm _).2).trans_eq ?_
  ring

/-- **The output density vanishes for long words.** -/
theorem length_of_kern_ne_zero (hf : StepFacts d φ t C c₀ cPath P) {Mρ Lρ : ℝ}
    (hq : NoiseBounds n t d.b Mρ Lρ) (w : d.Word) (hw : w.Valid)
    {F : Config g.X n ≃ Config g.X n} {G : Config g.X n → Config g.Y n ≃ Config g.Y n}
    (hFG : ∀ q V, runState (q, V) w.attempts = (F q, G q V))
    {K : Finset g.Y} {N : ℝ} (hN : 0 ≤ N) (hin : Inside d K N w.attempts)
    {v : Config g.X n} (hv : v ∈ core t n) (hvc : v ∈ chart t.τ) (z : Config g.Y n)
    (hz : kern d φ t K w.attempts F v z ≠ 0) :
    (w.attempts.length : ℝ) ≤ w.1.1.card + (w.1.1.card + 1) * (C * C * w.1.1.card) := by
  classical
  set L := w.attempts with hL
  have hunit : ∀ y, ‖centre g φ v y‖ = 1 := fun y => norm_centre hf hvc y
  set z' : Config g.Y n := fun y =>
    if y ∈ K then z y else ⟨centre g φ v y, mem_sphere_zero_iff_norm.mpr (hunit y)⟩ with hz'
  have hzz : ∀ y ∈ K, z y = z' y := fun y hy => by simp only [hz', ite_eq_left hy]
  rw [kern_congr_obs hf hN hin F v hzz] at hz
  unfold kern at hz
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hdpos : 0 < densList d L (F v, z') :=
    (densList_mem hf.prop L _).1.lt_of_ne' h2
  set r := undoList d L (F v, z') with hr
  have hrun : runState r L = (F v, z') := runState_undoList d L _
  have hr1 : r.1 = v := by
    have h3 := hFG r.1 r.2
    rw [Prod.mk.eta, hrun] at h3
    exact F.injective (congrArg Prod.fst h3).symm
  have hdens : ∀ y, 0 < noiseDens t d.b (centre g φ v y) (r.2 y) := by
    intro y
    refine (hq.mem _ (hunit y) _).1.lt_of_ne' ?_
    by_cases hy : y ∈ K
    · exact Finset.prod_ne_zero_iff.mp h1 y hy
    · have h3 : r.2 y = z' y := undoList_obs_off hf L
        (fun a ha => (hf.prop.locality a.1).1.trans (hin a ha).1) _ hy
      rw [h3]
      unfold noiseDens
      refine (div_pos (noiseProfile_pos_of_le ?_) (hq.pos _ (hunit y))).ne'
      simp only [hz', ite_eq_right hy, sub_self, norm_zero]
      exact (show 0 < t.ν₀ from hf.valid.2.2.2.2.2.2.1).le
  have hsupp : r ∈ d.inputSupport := by
    have h3 := mem_inputSupport hf hv hvc (fun y => hq.pos _ (hunit y)) r.2 hdens
    rw [← hr1, Prod.mk.eta] at h3
    exact h3
  have hsup : SupportedWord r L :=
    supportedWord_of_densList_pos hf.prop L r (by rw [hrun]; exact hdpos)
  exact length_le hf.prop w hw hsupp hsup

end SigmaModel.CalRestrictedLipschitz
