module

public import YMFlow.M2.Proofs.SmallBall.OneFlow

/-!
# SmallBall, helper: the probability bound for one flow (07:366-393)

`prob_bound` takes the numbers of one flow (`α = β_{m+1}`, `γ = β_m`, `x = log α`, `y = log γ`) with the
inequalities of the threshold at `x` and `y`, and puts together Steps 1-3: the event `𝒜` (Tail), the cube
gauge (CubeGauge), the balls of Step 3 and the noise, and the final comparison.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.SmallBall

variable {N : ℕ} {ε : ℝ}

/-- `CG d̃ δ ≤ 1`, from `c5` at `y`. -/
theorem cq_le_one {γ y x CG C₁ dt D : ℝ} (hγ : 0 < γ) (hy : y = Real.log γ) (hx1 : 1 ≤ x)
    (hxy : x ≤ y) (hD : 0 ≤ D) (hCG : 0 ≤ CG) (hdt0 : 0 ≤ dt) (hdt : dt ≤ C₁ * x ^ D)
    (c5 : CG * C₁ * (y ^ (D + 2) * Real.exp (-(1 / 2) * y)) ≤ 1) :
    CG * dt * (γ ^ (-(1 / 2 : ℝ)) * y ^ 2) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hC1 : 0 ≤ C₁ * x ^ D := hdt0.trans hdt
  have hγe : γ ^ (-(1 / 2 : ℝ)) = Real.exp (-(1 / 2) * y) := by
    rw [Real.rpow_def_of_pos hγ, ← hy]; ring_nf
  have hxyD : x ^ D ≤ y ^ D := Real.rpow_le_rpow hx0.le hxy hD
  have hyD : y ^ D * y ^ 2 = y ^ (D + 2) := by
    rw [Real.rpow_add hy0]; norm_cast
  have hC1' : 0 ≤ C₁ := by
    by_contra h
    have : C₁ * x ^ D < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) (Real.rpow_pos_of_pos hx0 D)
    linarith
  calc CG * dt * (γ ^ (-(1 / 2 : ℝ)) * y ^ 2) ≤ CG * (C₁ * y ^ D) * (Real.exp (-(1 / 2) * y) * y ^ 2) := by
        rw [hγe]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hdt.trans (mul_le_mul_of_nonneg_left hxyD hC1')) hCG) (by positivity)
    _ = CG * C₁ * (y ^ (D + 2) * Real.exp (-(1 / 2) * y)) := by rw [← hyD]; ring
    _ ≤ 1 := c5

/-- The plaquettes within `Ỹ`, times the tail: at most `1/2`, from `c4` at `y`. -/
theorem card_tail_le {n : ℕ} {x y C₁ dt D T : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) (hD : 0 ≤ D)
    (hdt0 : 0 ≤ dt) (hdt : dt ≤ C₁ * x ^ D) (hn : (n : ℝ) ≤ 16 * dt ^ 4) (hT : 0 ≤ T)
    (c4 : 16 * C₁ ^ 4 * y ^ (4 * D) * T ≤ 1 / 2) : (n : ℝ) * T ≤ 1 / 2 := by
  have hx0 : 0 < x := by linarith
  have h1 : dt ^ 4 ≤ C₁ ^ 4 * y ^ (4 * D) := by
    have h2 : dt ^ 4 ≤ (C₁ * x ^ D) ^ 4 := pow_le_pow_left₀ hdt0 hdt 4
    have h3 : (x ^ D) ^ 4 = x ^ (4 * D) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; ring_nf
    have h4 : x ^ (4 * D) ≤ y ^ (4 * D) := Real.rpow_le_rpow hx0.le hxy (by linarith)
    calc dt ^ 4 ≤ (C₁ * x ^ D) ^ 4 := h2
      _ = C₁ ^ 4 * x ^ (4 * D) := by rw [mul_pow, h3]
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  calc (n : ℝ) * T ≤ (16 * (C₁ ^ 4 * y ^ (4 * D))) * T :=
        mul_le_mul_of_nonneg_right (hn.trans (by linarith)) hT
    _ = 16 * C₁ ^ 4 * y ^ (4 * D) * T := by ring
    _ ≤ 1 / 2 := c4

/-- **Steps 1-3 for one flow.** -/
theorem prob_bound (hN : 0 < N) {K : Construction N ε} {c₁ : ℝ} (hc₁ : LogRadius N c₁)
    {D : ℝ} (hD0 : 0 ≤ D) {CG : ℝ} (hCGpos : 0 < CG) (hCGb : CubeGaugeBody K CG)
    {cT CT : ℝ} (hTail : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), Tail.Body F m hm cT CT)
    (hSide : Side.Stmt N ε K)
    {Ke re : ℝ} (hKe : 0 ≤ Ke) (hexp : ∀ X : Lie N, ‖X‖ < re → absSU (expSU X) ≤ Ke * ‖X‖)
    {KL rL : ℝ} (hKL : 0 ≤ KL)
    (hlip : ∀ V W : SU N, fd V 1 < rL → fd W 1 < rL → absSU V < c₁ → absSU W < c₁ →
      ‖(logSU V).mat - (logSU W).mat‖ ≤ KL * fd V W)
    {C₁ C₆ : ℝ} (hC₁ : C₁ = (K.b : ℝ) + 2 * (((K.R₀ + 2) * K.b : ℕ) : ℝ) + 1)
    (hC₆ : C₆ = (8 * (1 + Real.sqrt N * Ke) ^ 2 + 16 * N * CG ^ 2 * C₁ ^ 2) +
      2 * N ^ 2 * (Real.log (10 * N * (KL + 1)) + D + 1))
    (F : Flow K) (m : ℕ) (hm : F.Def (m + 1))
    (hα0 : 0 < F.βs (m + 1)) (hαγ : F.βs (m + 1) ≤ F.βs m) (hγ2 : F.βs m ≤ 2 * F.βs (m + 1))
    (hx1 : 1 ≤ Real.log (F.βs (m + 1))) (hxy : Real.log (F.βs (m + 1)) ≤ Real.log (F.βs m))
    (hy2 : Real.log (F.βs m) ≤ 2 * Real.log (F.βs (m + 1)))
    (c2 : 2 * C₁ * Real.log (F.βs (m + 1)) ^ D < Real.exp ((Real.exp (Real.log (F.βs (m + 1))) / 2 -
      K.βstar - kappa N * Real.log K.b) / kappa N))
    (c3 : Real.log (F.βs m) ^ 2 ≤ K.c * Real.exp (Real.log (Real.log (F.βs m)) ^ 2))
    (c4 : 16 * C₁ ^ 4 * Real.log (F.βs m) ^ (4 * D) * Real.exp (CT * Real.log (F.βs m)) *
      Real.exp (-(cT * Real.log (F.βs m) ^ 4)) ≤ 1 / 2)
    (c5 : CG * C₁ * (Real.log (F.βs m) ^ (D + 2) * Real.exp (-(1 / 2) * Real.log (F.βs m))) ≤ 1)
    (c7 : 64 * C₆ + 1 ≤ Real.log (F.βs (m + 1)) ^ 5)
    {ρ : ℝ} (hρ : ρ = (F.βs (m + 1) ^ ((1 : ℝ) / 2))⁻¹ * (Real.log (F.βs (m + 1)) ^ D + 1))
    (t1 : (Real.sqrt N * Ke + 1) * ρ < c₁) (t2 : (Real.sqrt N * Ke + 1) * ρ < rL) (t3 : ρ < re)
    (t4 : ρ < c₁)
    (o : Pt (Torus (F.side (m + 1)))) (d : ℕ) (hd : (d : ℝ) ≤ Real.log (F.βs (m + 1)) ^ D)
    (B : Field (Torus (F.side (m + 1))) (Lie N))
    (hB : ∀ e, M2.LinkOfCubeSideT o d e → ‖B e‖ ≤ Real.log (F.βs (m + 1)) ^ D)
    (hEm : MeasurableSet {U : Field (Torus (F.side (m + 1))) (SU N) |
      ∃ g : Gauge (Torus (F.side (m + 1))) N, ∀ e, M2.LinkOfCubeSideT o d e →
        absSU (gaugeAct g U e) < c₁ ∧
          ‖F.βs (m + 1) ^ ((1 : ℝ) / 2) • logSU (gaugeAct g U e) - B e‖ ≤ F.βs (m + 1) ^ (-D)}) :
    ENNReal.ofReal (Real.exp (-(Real.log (F.βs (m + 1)) ^ (6 * D + 9)))) ≤
      F.law (m + 1) hm {U : Field (Torus (F.side (m + 1))) (SU N) |
        ∃ g : Gauge (Torus (F.side (m + 1))) N, ∀ e, M2.LinkOfCubeSideT o d e →
          absSU (gaugeAct g U e) < c₁ ∧
            ‖F.βs (m + 1) ^ ((1 : ℝ) / 2) • logSU (gaugeAct g U e) - B e‖ ≤ F.βs (m + 1) ^ (-D)} := by
  classical
  unfold CubeGaugeBody at hCGb
  set α := F.βs (m + 1) with hαdef
  set γ := F.βs m with hγdef
  set x := Real.log α with hxdef
  set y := Real.log γ with hydef
  have hγ0 : 0 < γ := lt_of_lt_of_le hα0 hαγ
  have hy0 : 0 < y := by linarith
  set a := α ^ ((1 : ℝ) / 2) with hadef
  have ha0 : 0 < a := Real.rpow_pos_of_pos hα0 _
  have ha2 : a ^ 2 = α := by
    rw [hadef, ← Real.rpow_natCast, ← Real.rpow_mul hα0.le]; norm_num
  set r := α ^ (-D) with hrdef
  have hr0 : 0 < r := Real.rpow_pos_of_pos hα0 _
  have hα1 : 1 ≤ α := by
    have := Real.add_one_le_exp x
    rw [hxdef, Real.exp_log hα0] at this; linarith
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hα1 (by linarith)
  have hxD : 1 ≤ x ^ D := Real.one_le_rpow hx1 hD0
  set s := r / (a * (KL + 1)) with hsdef
  have hs0 : 0 < s := by positivity
  have hsa : s ≤ a⁻¹ := by
    calc s = (r / (KL + 1)) * a⁻¹ := by rw [hsdef]; field_simp
      _ ≤ 1 * a⁻¹ := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by linarith))
          (by positivity)
      _ = a⁻¹ := one_mul _
  have hsρ : s ≤ ρ := by
    rw [hρ]; exact hsa.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hs1 : s ≤ 1 := (hsρ.trans t4.le).trans hc₁.2.1
  have hsr : a * (KL * s) ≤ r := by
    calc a * (KL * s) = r * (KL / (KL + 1)) := by rw [hsdef]; field_simp
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by linarith)) hr0.le
      _ = r := mul_one r
  -- the fine cube `Ỹ`
  set h := F.side_succ hm with hh
  set R₁ := (K.R₀ + 2) * K.b with hR₁
  set dt := K.b * d + 2 * R₁ + 1 with hdtdef
  have hdtR : (dt : ℝ) ≤ C₁ * x ^ D := by
    rw [hC₁, hdtdef]
    push_cast
    have hb : (0 : ℝ) ≤ K.b := Nat.cast_nonneg _
    have h1 : (K.b : ℝ) * d ≤ K.b * x ^ D := mul_le_mul_of_nonneg_left hd hb
    have h2 : (0 : ℝ) ≤ 2 * (R₁ : ℝ) + 1 := by positivity
    have h3 : 2 * (R₁ : ℝ) + 1 ≤ (2 * (R₁ : ℝ) + 1) * x ^ D := le_mul_of_one_le_right h2 hxD
    rw [hR₁] at h3
    push_cast at h3
    nlinarith
  have hside' : 2 * dt < (F.side m : ℕ) := by
    have := side_bound hSide F m hm rfl hα0 hαγ hdtR c2
    exact_mod_cast this
  have hdt1 : 1 ≤ dt := by omega
  set z := corner h o R₁ with hz
  -- Step 1: the event `𝒜`
  set δ := γ ^ (-(1 / 2 : ℝ)) * y ^ 2 with hδdef
  have hδ0 : 0 < δ := by positivity
  have hγδ : γ * δ ^ 2 = y ^ 4 := by
    rw [hδdef, mul_pow, ← mul_assoc, mul_comm γ, rpow_neg_half_sq hγ0]; ring
  have hτ : δ ≤ F.tau m hm.prev := delta_le_tau hγ0 rfl c3 (F.adm m hm.prev).tau_bounds.1
  obtain ⟨gt, -, hgt⟩ := hCGb _ _ h z dt hdt1 hside'
  set Ps := Finset.univ.filter (PlaqWithin (CubeGauge.InCornerCube z dt)) with hPs
  set A := {U : Field (Torus (F.side m)) (SU N) | ∀ p ∈ Ps, absSU (hol U p) ≤ δ} with hAdef
  set T := Real.exp (CT * y) * Real.exp (-(cT * y ^ 4)) with hT
  haveI := isProbabilityMeasure_flowLaw K.b_pos K.βstar K.Q K.Q_meas F.n F.L' F.βs m hm.prev
  have hA : (2 : ℝ≥0∞)⁻¹ ≤ F.law m hm.prev A := by
    refine good_event_half _ Ps δ T (fun p _ => ?_) ?_
    · have := hTail F m hm.prev p δ hδ0
      rwa [tail_value hγ0 rfl rfl hτ] at this
    · have hn : (Ps.card : ℝ) ≤ 16 * (dt : ℝ) ^ 4 := by
        have := card_plaq_corner (F.side m) z dt
        exact_mod_cast this
      exact card_tail_le hx1 hxy hD0 (Nat.cast_nonneg _) hdtR hn (by positivity)
        ((le_of_eq (by ring)).trans c4)
  -- Step 2: the cube gauge
  have hCq : CG * dt * δ ≤ 1 := cq_le_one hγ0 rfl hx1 hxy hD0 hCGpos.le (Nat.cast_nonneg _) hdtR c5
  have hCq0 : 0 ≤ CG * dt * δ := by positivity
  set Y := Finset.univ.filter (M2.LinkOfCubeSideT o d) with hY
  have hgt' : ∀ U ∈ A, ∀ e ∈ Y,
      (∀ ω ω', K.Q h (gaugeAct (gt U) U) ω e = K.Q h (gaugeAct (gt U) U) ω' e) ∧
      ∀ ω, K.Q h (gaugeAct (gt U) U) ω e =
          gt U (coarsePt h e.1) * K.Q h U ω e * (gt U (coarsePt h e.tgt))⁻¹ ∧
        absSU (K.Q h (gaugeAct (gt U) U) ω e) ≤ CG * dt * δ := by
    intro U hU e he
    have hplaq : ∀ p, PlaqWithin (CubeGauge.InCornerCube z dt) p → absSU (hol U p) ≤ δ :=
      fun p hp => hU p (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
    obtain ⟨-, h2, h3⟩ := (hgt δ U hδ0.le hplaq).2 hCq e
      (fun x hx => inCorner_side h (Finset.mem_filter.1 he).2.1 (by omega) x hx)
    exact ⟨h2, h3⟩
  -- Step 3: the balls
  have hBρ : ∀ e ∈ Y, a⁻¹ * ‖B e‖ ≤ ρ := fun e he => by
    rw [hρ]
    exact mul_le_mul_of_nonneg_left ((hB e (Finset.mem_filter.1 he).2).trans (by linarith))
      (by positivity)
  have hS : ∀ e ∈ Y, ∀ W, fd W ((fun e => expSU (a⁻¹ • B e)) e) < s →
      W ∈ (fun e => {W : SU N | absSU W < c₁ ∧ ‖a • logSU W - B e‖ ≤ r}) e :=
    fun e he W hW => good_ball hN hc₁ hKe hKL hexp hlip ha0 (B e) (hBρ e he) hsρ hsr t1 t2 t3 t4 W hW
  set Pb := γ * ((s + Real.sqrt N * Ke * ρ + Real.sqrt N * (CG * dt * δ)) ^ 2 / 2) with hPbdef
  have hPb : ∀ e ∈ Y, γ * ((s + fd ((fun e => expSU (a⁻¹ • B e)) e) 1 +
      Real.sqrt N * (CG * dt * δ)) ^ 2 / 2) ≤ Pb := by
    intro e he
    have h1 := fd_W0_le hN hKe hexp ha0 (B e) (hBρ e he) t3
    have h0 : 0 ≤ s + fd (expSU (a⁻¹ • B e)) 1 + Real.sqrt N * (CG * dt * δ) :=
      add_nonneg (add_nonneg hs0.le (fd_nonneg _ _)) (mul_nonneg (Real.sqrt_nonneg _) hCq0)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ h0 (by linarith) 2) (by norm_num)) hγ0.le
  have key := law_ge hN F m hm _ hEm Y A (measurableSet_good Ps δ) hA gt (CG * dt * δ) hgt'
    (fun e => expSU (a⁻¹ • B e)) s Pb (fun e => {W : SU N | absSU W < c₁ ∧ ‖a • logSU W - B e‖ ≤ r})
    hS (fun V ⟨g, hg⟩ => ⟨g, fun e he => hg e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)⟩)
    hγ0.le hPb
  refine le_trans ?_ key
  -- the final comparison
  have hPb0 : 0 ≤ Pb := by positivity
  have hPbC := Pb_bound (k := Real.sqrt N * Ke) (n := (N : ℝ)) (CG := CG) hα0 hγ2 hγ0.le ha2 ha0
    hx1 hy0.le hy2 hD0 hρ hsρ hs0.le (mul_nonneg (Real.sqrt_nonneg _) hKe) (Nat.cast_nonneg N)
    hdtR (Nat.cast_nonneg _) hγδ hδ0.le hCGpos.le
  obtain ⟨hΛ0, hΛ⟩ := lambda_bound hα0 rfl hx1 rfl hKL (by exact_mod_cast hN : (1 : ℝ) ≤ N) hD0
    hPbC hPb0
  exact final_ennreal hN hs0 hs1 (final_real hx1 hD0 hΛ0 (hΛ.trans_eq (by rw [hC₆]))
    (count_real hx1 hD0 hd (card_links_cube _ o d)) c7)

end YMFlow.M2.Proofs.SmallBall
