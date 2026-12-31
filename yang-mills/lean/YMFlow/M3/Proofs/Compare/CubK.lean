module

public import YMFlow.M3.Proofs.Compare.TvB

/-!
# l.compare: the cubic graph with the commutator (Step 4, B:739-755)

With `ℳ₁ = 𝓘₀ℳ_c + O₀` the commutator line `χ_R(𝒟ℳ₁) - 𝒟(χ_Rℳ₁)` is the sum of the composed lines of the `O₀` part (weight `thA`), of
`𝓘₀ℳ_c` with the remainder of the weight of second order (`thB`), and with its linear part (`tvB_i`). Each graph is `O(R⁻¹(1 + log R)^C)`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward
open scoped ContDiff

variable {N : ℕ}

/-! ## The order `R⁻¹(1 + log R)^C` -/

/-- `f(R) = O(R⁻¹(1 + log R)^C)`. -/
@[expose] def OR (f : ℝ → ℝ) : Prop := ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → |f R| ≤ C * R⁻¹ * (1 + Real.log R) ^ C

theorem OR.pos {f : ℝ → ℝ} (h : OR f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → |f R| ≤ C * R⁻¹ * (1 + Real.log R) ^ C := by
  obtain ⟨C, h⟩ := h
  refine ⟨|C|, abs_nonneg C, fun R hR => (h R hR).trans ?_⟩
  have hR0 : 0 < R⁻¹ := inv_pos.2 (by linarith)
  have h0 : 0 ≤ (1 + Real.log R) ^ C := Real.rpow_nonneg (by linarith [Lib.Taylor.one_le_one_add_log hR]) _
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hR0.le) (sz_log_mono hR (le_abs_self C)) h0 (by positivity)

theorem OR.congr {f g : ℝ → ℝ} (h : OR f) (e : ∀ R, 2 ≤ R → g R = f R) : OR g := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, fun R hR => by rw [e R hR]; exact h R hR⟩

theorem OR.add {f g : ℝ → ℝ} (hf : OR f) (hg : OR g) : OR fun R => f R + g R := by
  obtain ⟨C, hC, hf⟩ := hf.pos
  obtain ⟨D, hD, hg⟩ := hg.pos
  refine ⟨C + D, fun R hR => (abs_add_le _ _).trans ?_⟩
  have hR0 : 0 < R⁻¹ := inv_pos.2 (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (sz_log_mono hR (show C ≤ C + D by linarith)) (mul_nonneg hC hR0.le)
  have h2 := mul_le_mul_of_nonneg_left (sz_log_mono hR (show D ≤ C + D by linarith)) (mul_nonneg hD hR0.le)
  have := hf R hR
  have := hg R hR
  calc |f R| + |g R| ≤ C * R⁻¹ * (1 + Real.log R) ^ (C + D) + D * R⁻¹ * (1 + Real.log R) ^ (C + D) := by linarith
    _ = _ := by ring

theorem OR.smul {f : ℝ → ℝ} (hf : OR f) (c : ℝ) : OR fun R => c * f R := by
  obtain ⟨C, hC, hf⟩ := hf.pos
  refine ⟨(|c| + 1) * C, fun R hR => ?_⟩
  have hR0 : 0 < R⁻¹ := inv_pos.2 (by linarith)
  rw [abs_mul]
  have h1 := sz_log_mono hR (show C ≤ (|c| + 1) * C by nlinarith [abs_nonneg c, mul_nonneg (abs_nonneg c) hC])
  have h0 : 0 ≤ (1 + Real.log R) ^ C := Real.rpow_nonneg (by linarith [Lib.Taylor.one_le_one_add_log hR]) _
  calc |c| * |f R| ≤ (|c| + 1) * (C * R⁻¹ * (1 + Real.log R) ^ C) :=
        mul_le_mul (by linarith) (hf R hR) (abs_nonneg _) (by positivity)
    _ ≤ (|c| + 1) * (C * R⁻¹ * (1 + Real.log R) ^ ((|c| + 1) * C)) := by gcongr
    _ = _ := by ring

theorem OR.sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i, OR (f i)) : OR fun R => ∑ i ∈ s, f i R := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun R _ => by simp⟩
  | insert a s ha ih =>
    have e : (fun R => ∑ i ∈ insert a s, f i R) = fun R => f a R + ∑ i ∈ s, f i R := funext fun R => Finset.sum_insert ha
    rw [e]; exact (h a).add ih

/-- A bound of l.twovertices whose powers of `R` give `R⁻¹`. -/
theorem OR.of_bound {f : ℝ → ℝ} {C : ℝ} {P : ℝ → ℝ} {D : ℝ} (h : ∀ R, 2 ≤ R → |f R| ≤ C * P R * (1 + Real.log R) ^ C)
    (hP : ∀ R, 2 ≤ R → 0 ≤ P R ∧ P R ≤ D * R⁻¹) : OR f := by
  have hD : 0 ≤ D := by
    have h1 := (hP 2 le_rfl).1.trans (hP 2 le_rfl).2
    have : (0 : ℝ) < 2⁻¹ := by norm_num
    exact nonneg_of_mul_nonneg_left h1 this
  refine ⟨|C| * D + |C|, fun R hR => (h R hR).trans ?_⟩
  obtain ⟨p0, p1⟩ := hP R hR
  have hR0 : 0 < R⁻¹ := inv_pos.2 (by linarith)
  have hC := abs_nonneg C
  have h0 : 0 ≤ (1 + Real.log R) ^ C := Real.rpow_nonneg (by linarith [Lib.Taylor.one_le_one_add_log hR]) _
  have h2 := sz_log_mono hR (show C ≤ |C| * D + |C| by nlinarith [le_abs_self C, mul_nonneg hC hD])
  have h3 : C * P R ≤ (|C| * D + |C|) * R⁻¹ := by
    calc C * P R ≤ |C| * (D * R⁻¹) := mul_le_mul (le_abs_self C) p1 p0 hC
      _ ≤ _ := by nlinarith [mul_nonneg hC hR0.le]
  exact mul_le_mul h3 h2 h0 (by positivity)

/-! ## Linearity in the composed line -/

theorem T2_add (V V' : (Fin 3 → JSlot N) → T3) (k k' : JSlot N → JSlot N → T3) (L₁ L₂ : TKer N JSite JSite) :
    T2 V V' (fun e z => k e z + k' e z) L₁ L₂ = fun s => T2 V V' k L₁ L₂ s + T2 V V' k' L₁ L₂ s := by
  funext s; unfold T2; ring

theorem smC_T2_sum {b : ℕ} {a : I6} {V V' : (Fin 3 → JSlot N) → T3} {L₁ L₂ : TKer N JSite JSite} {ι : Type} (s : Finset ι)
    {k : ι → JSlot N → JSlot N → T3} (h : ∀ i, SmC b a w1 (T2 V V' (k i) L₁ L₂)) :
    SmC b a w1 (T2 V V' (fun e z => ∑ i ∈ s, k i e z) L₁ L₂) ∧
      CG b a w1 (T2 V V' (fun e z => ∑ i ∈ s, k i e z) L₁ L₂) = ∑ i ∈ s, CG b a w1 (T2 V V' (k i) L₁ L₂) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : T2 V V' (fun e z => ∑ i ∈ (∅ : Finset ι), k i e z) L₁ L₂ = fun _ => 0 := by funext s; unfold T2; simp
    rw [e]
    refine ⟨smC_zero, ?_⟩
    unfold CG; simp
  | insert i s hi ih =>
    have e : T2 V V' (fun e z => ∑ i ∈ insert i s, k i e z) L₁ L₂ = fun t => T2 V V' (k i) L₁ L₂ t + T2 V V' (fun e z => ∑ i ∈ s, k i e z) L₁ L₂ t := by
      rw [← T2_add]
      exact congrArg (fun k => T2 V V' k L₁ L₂) (funext fun e => funext fun z => Finset.sum_insert hi)
    rw [e, Finset.sum_insert hi, CG_add (h i) ih.1, ih.2]
    exact ⟨smC_add (h i) ih.1, rfl⟩

section Main

variable {ε : ℝ} (K : Construction N ε) {X : Lie N} {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  {χ : ℝ → ℝ} {Mc M : ℝ → TKer N (Pt ℤ) JLink} {Fn : FnT N} {C : ℝ} {Cq A : ℕ → ℝ} {G : ℝ → TKer N JLink JLink}

theorem hs_mc1 (h : McOk K.b X Mc Fn C Cq A) :
    TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (mcL K.b X Mc Fn fun _ _ => 1) fun R => 1 * R ^ (-3 : ℝ) := by
  refine hs_mcL (T := fun _ => 1) (B := fun _ => 1) (B₀ := 1) (YMFlow.Lib.Misc.K_b_pos K) h (fun _ _ => zero_le_one) (fun _ _ => contDiff_const)
    (fun _ => zero_le_one) (fun R hR q x _ => ?_) zero_le_one fun R _ x => by rw [abs_one, one_mul]
  rw [one_mul, one_mul]
  rcases q with _ | q
  · rw [norm_iteratedFDeriv_zero, norm_one, Nat.cast_zero, neg_zero, Real.rpow_zero]
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero q), Pi.zero_apply, norm_zero]
    exact Real.rpow_nonneg (by linarith) _

theorem kg_mc1 (h : McOk K.b X Mc Fn C Cq A) {R : ℝ} (hR : 2 ≤ R) :
    KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => mcL K.b X Mc Fn (fun _ _ => 1) R :=
  kg_at (kr_of_hasSize (hs_mc1 K h) ⟨1, -3, zero_le_one, fun _ _ => le_rfl⟩) hR

/-- **The commutator line is the sum of three composed lines.** -/
theorem kap_split (h : McOk K.b X Mc Fn C Cq A) (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) (hM : KP K.b (fun _ : Unit => 1) fun _ => M R)
    (hMr : KP K.b (fun _ : Unit => 1) fun _ => M R - (IzeroKer K X).mul (Mc R)) (e z : JSlot N) :
    lin (sG (comD K X χ R (M R))) ![e, z] = kap (thA K.b χ R) (vD K.b X 0) idK (sN (M R - (IzeroKer K X).mul (Mc R))) e z +
      (kap (thB K.b χ R) (vD K.b X 0) (i0K K X) (mcL K.b X Mc Fn (fun _ _ => 1) R) e z +
        ∑ i, kap (thC K.b i) (vD K.b X 0) (i0K K X) (mcL K.b X Mc Fn (gI χ i) R) e z) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vd := vok_vD K X 0
  have vi := vok_i0K K X
  have k1 := kg_mc1 K h hR
  obtain ⟨B, hB⟩ := thA_bdd (b := K.b) hχ R
  obtain ⟨B', hB'⟩ := thB_bdd (b := K.b) hχ hR
  obtain ⟨B'', hB''⟩ := thL_bdd (b := K.b) hχ hR
  rw [← kap_thL hb vd vi (fun i => kg_mcI K h hχ i hR), comD_kap K X R hχ hM (vok_idK hb X) (kg_sN1 K hM) (idK_sum _)]
  have e1 : kap (thA K.b χ R) (vD K.b X 0) (i0K K X) (mcL K.b X Mc Fn (fun _ _ => 1) R) e z =
      kap (thB K.b χ R) (vD K.b X 0) (i0K K X) (mcL K.b X Mc Fn (fun _ _ => 1) R) e z +
        kap (thL K.b χ R) (vD K.b X 0) (i0K K X) (mcL K.b X Mc Fn (fun _ _ => 1) R) e z := by
    unfold kap
    rw [← (sm_kap hb vd vi k1 hB' e z).summable.tsum_add (sm_kap hb vd vi k1 hB'' e z).summable]
    refine tsum_congr fun q => ?_
    rw [← add_smul, thB, sub_add_cancel]
  rw [← e1]
  obtain ⟨s1, e1⟩ := kap_fub hb vd (vok_idK hb X) (kg_sN1 K hM) (fun _ _ _ _ _ => rfl) hB (idK_sum _) e z
  obtain ⟨s2, e2⟩ := kap_fub hb vd (vok_idK hb X) (kg_sN1 K hMr) (fun _ _ _ _ _ => rfl) hB (idK_sum _) e z
  obtain ⟨s3, e3⟩ := kap_fub hb vd vi k1 (fun _ _ _ _ _ => rfl) hB (lin_IM K h hR k1) e z
  rw [e1, e2, e3, ← s2.summable.tsum_add s3.summable]
  refine tsum_congr fun x => ?_
  rw [← smul_add, ← mul_add, sN_sub, lin_sub, sub_add_cancel]

/-- **The cubic graph with the commutator is `O(R⁻¹(1 + log R)^C)`.** -/
theorem cubK (hTV : TwoVertices.Stmt N) (hX : ‖X‖ = 1) (h : McOk K.b X Mc Fn C Cq A) (hχ : IsCutoff χ)
    (hG : TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (fun R => sG (G R)) fun R => R ^ (-2 : ℝ))
    (hG' : TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (fun R => sG (G R) - lineLead K.b X (gL K.b X) R)
      fun R => R ^ (-2 : ℝ) * R⁻¹)
    (hM : KR (finePtSites K.b) (jointLinkSites K.b) M)
    (hMr : IsClassO X (JSpace.fineP.sites K.b) (JSpace.joint.sites K.b) (JSpace.fineP.typ K.b) (JSpace.joint.typ K.b) 0
      fun R => M R - (IzeroKer K X).mul (Mc R)) (kMr : KR (finePtSites K.b) (jointLinkSites K.b) fun R => M R - (IzeroKer K X).mul (Mc R)) :
    OR fun R => CG K.b (.inl 1) w1 (T2 (vP K X W0 2) (vP K X W0 2) (fun e z => lin (sG (comD K X χ R (M R))) ![e, z]) (sG (G R)) (sG (G R))) 2 := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vv := vok_vP K X W0 2
  obtain ⟨La, hLa, tha⟩ := thOk_A (b := K.b) hχ
  obtain ⟨Lb, hLb, thb⟩ := thOk_B (b := K.b) hχ
  obtain ⟨sa, Ca, ha⟩ := tv7_i hTV hb hX vv vv (vok_vD K X 0) (vok_idK hb X) hG (hasSize_sN hb hMr) hG (fun R hR => kg_sN1 K (kg_at kMr hR))
    (fun R hR => mul_nonneg hLa (inv_nonneg.2 (by linarith))) tha fun R _ => thA_bdd hχ R
  obtain ⟨sb, Cb, hb'⟩ := tv7_i hTV hb hX vv vv (vok_vD K X 0) (vok_i0K K X) hG (hs_mc1 K h) hG (fun R hR => kg_mc1 K h hR)
    (fun R hR => mul_nonneg hLb (sq_nonneg _)) thb fun R hR => thB_bdd hχ hR
  have hc := fun i => tvB_i K W0 hTV hX h hχ hG hG' i
  have oa : OR fun R => CG K.b (.inl 1) w1 (T2 (vP K X W0 2) (vP K X W0 2) (kap (thA K.b χ R) (vD K.b X 0) idK
      (sN (M R - (IzeroKer K X).mul (Mc R)))) (sG (G R)) (sG (G R))) 2 := by
    refine OR.of_bound (C := Ca) (P := fun R => La * R⁻¹) (D := La) (fun R hR => (ha R hR).trans (le_of_eq ?_))
      fun R hR => ⟨mul_nonneg hLa (inv_nonneg.2 (by linarith)), le_rfl⟩
    have hR0 : 0 < R := by linarith
    have e1 : R ^ (-2 : ℝ) * R ^ (((0 : ℤ) : ℝ) - 4) * R ^ (-2 : ℝ) * R ^ 8 = 1 := by
      rw [← Real.rpow_natCast R 8, ← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_add hR0]; norm_num
    calc _ = Ca * (La * R⁻¹) * (R ^ (-2 : ℝ) * R ^ (((0 : ℤ) : ℝ) - 4) * R ^ (-2 : ℝ) * R ^ 8) * (1 + Real.log R) ^ Ca := by ring
      _ = _ := by rw [e1, mul_one]
  have ob : OR fun R => CG K.b (.inl 1) w1 (T2 (vP K X W0 2) (vP K X W0 2) (kap (thB K.b χ R) (vD K.b X 0) (i0K K X)
      (mcL K.b X Mc Fn (fun _ _ => 1) R)) (sG (G R)) (sG (G R))) 2 := by
    refine OR.of_bound (C := Cb) (P := fun R => Lb * R⁻¹) (D := Lb) (fun R hR => (hb' R hR).trans (le_of_eq ?_))
      fun R hR => ⟨mul_nonneg hLb (inv_nonneg.2 (by linarith)), le_rfl⟩
    have hR0 : 0 < R := by linarith
    have e1 : R⁻¹ * (R ^ (-2 : ℝ) * (1 * R ^ (-3 : ℝ)) * R ^ (-2 : ℝ) * R ^ 8) = 1 := by
      rw [← Real.rpow_natCast R 8, ← Real.rpow_neg_one R, one_mul, ← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
      norm_num
    calc _ = Cb * (Lb * R⁻¹) * (R⁻¹ * (R ^ (-2 : ℝ) * (1 * R ^ (-3 : ℝ)) * R ^ (-2 : ℝ) * R ^ 8)) * (1 + Real.log R) ^ Cb := by ring
      _ = _ := by rw [e1, mul_one]
  have oc := OR.sum (Finset.univ : Finset Dir) fun i => (⟨(hc i).2.choose, (hc i).2.choose_spec⟩ : OR _)
  refine (oa.add (ob.add oc)).congr fun R hR => ?_
  have e1 : (fun e z => lin (sG (comD K X χ R (M R))) ![e, z]) = fun e z => _ :=
    funext fun e => funext fun z => kap_split K h hχ hR (kg_at hM hR) (kg_at kMr hR) e z
  have s3 := smC_T2_sum (Finset.univ : Finset Dir) fun i => (hc i).1 R hR
  rw [e1, T2_add, CG_add (sa R hR) (by rw [T2_add]; exact smC_add (sb R hR) s3.1), T2_add, CG_add (sb R hR) s3.1, s3.2]
  simp only [T3.add_apply, T3.finset_sum_apply]

end Main

end YMFlow.M3.Proofs.Compare
