module

public import KPZ.Proofs.Sec11.Kernels.ModulusMoment

/-! The limiting spatial and temporal modulus of Lemma 11.2. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.KernelEstimates

variable {η : Mollifier} {Cw δ cStar G : ℝ}

private theorem six_card (s s' t t' u v : ℝ) :
    ({s, s', t, t', u, v} : Finset ℝ).card ≤ 6 := by
  classical
  have h₁ := Finset.card_insert_le s ({s', t, t', u, v} : Finset ℝ)
  have h₂ := Finset.card_insert_le s' ({t, t', u, v} : Finset ℝ)
  have h₃ := Finset.card_insert_le t ({t', u, v} : Finset ℝ)
  have h₄ := Finset.card_insert_le t' ({u, v} : Finset ℝ)
  have h₅ := Finset.card_insert_le u ({v} : Finset ℝ)
  simp only [Finset.card_singleton] at h₅
  omega

private theorem truncate_modulus {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S)
    (hCw : 1 ≤ Cw) (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {p M e b L K : ℝ} (hp : 1 ≤ p) (hM : 1 ≤ M) (he : 0 < e) (hK : 0 ≤ K)
    {X V : (n : ℕ) → (S n).Ω → ℝ≥0∞}
    (hX : ∀ᶠ n in atTop, Measurable (X n) ∧ eLpNorm (X n) (ENNReal.ofReal (2 * p)) (S n).P ≤ ENNReal.ofReal b)
    (hV : ∀ᶠ n in atTop, Measurable (V n) ∧
      eLpNorm (V n) (ENNReal.ofReal (2 * p)) (S n).P ≤ ENNReal.ofReal K ∧
      eLpNorm (V n) 1 (S n).P ≤ ENNReal.ofReal L)
    (J : Finset ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hgood : ∀ R : ℝ, 0 < R →
      ∀ᶠ n in atTop, ∀ ω : (S n).Ω, V n ω ≤ ENNReal.ofReal R →
        ω ∉ badGridFamily (S n) η J M e → X n ω ≤ ENNReal.ofReal a * V n ω ^ 2) :
    ∀ᶠ n in atTop, eLpNorm (X n) (ENNReal.ofReal p) (S n).P ≤ ENNReal.ofReal (a * K ^ 2 + e) := by
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨k, hk, hbudget⟩ := exists_probability_budget (b := b) hp0 he
  have hk2 : 0 < k / 2 := ENNReal.div_pos hk.ne' (by norm_num)
  have hR := (tail_majorant_tendsto L).eventually_lt_const hk2
  obtain ⟨R, hR₀, hR₁⟩ := ((eventually_gt_atTop (0 : ℝ)).and hR).exists
  have hbad := (badGridFamily_tendsto hCw hg hS J hM he).eventually_lt_const hk2
  filter_upwards [hX, hV, hbad, hgood R hR₀] with n hnX hnV hbad' hgn
  let P := (S n).P
  let E₁ : Set (S n).Ω := {ω | ENNReal.ofReal R < V n ω}
  let E₂ := badGridFamily (S n) η J M e
  let E := toMeasurable P (E₁ ∪ E₂)
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have hEP : P E ≤ k := by
    rw [measure_toMeasurable]
    calc
      _ ≤ P E₁ + P E₂ := measure_union_le _ _
      _ ≤ k / 2 + k / 2 := add_le_add
        ((tail_one hnV.1 hR₀ hnV.2.2).trans hR₁.le) hbad'.le
      _ = k := ENNReal.add_halves k
  have hevent : ∀ᵐ ω ∂P, ω ∉ E → X n ω ≤ ENNReal.ofReal a * V n ω ^ 2 :=
    Eventually.of_forall fun ω hω => hgn ω
      (le_of_not_gt fun h => hω (subset_toMeasurable _ _ (Or.inl h)))
      (fun h => hω (subset_toMeasurable _ _ (Or.inr h)))
  have hr : 0 ≤ 1 / p - 1 / (2 * p) :=
    sub_nonneg.2 (one_div_le_one_div_of_le hp0 (by linarith))
  have hnorm := bound_with_exception hp hnX.1 hnV.1 hE hevent
    ((mul_le_mul_right (ENNReal.rpow_le_rpow hEP hr) _).trans hbudget) hnX.2
  refine hnorm.trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg ha (sq_nonneg _)) he.le, ENNReal.ofReal_mul ha]
  exact add_le_add (mul_le_mul_right ((pow_le_pow_left' hnV.2.1 2).trans_eq
    (ENNReal.ofReal_pow hK 2).symm) _) le_rfl

/-- An eventual upper norm bound. The two constants used for the finite collection
of gains come from exponents (1) and (2p). -/
public theorem modulus_bound (hbox : PeriodicBoxBounds.Stmt) (hCw : 1 ≤ Cw)
    (hg : HasUniformGrowthBounds η Cw δ cStar G) {p ε : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℕ → KernelScale Cw), IsJointScaling η S →
      ∀ M s t s' t' τ : ℝ, 1 ≤ M → ε ≤ t - s → t - s ≤ 1 / ε →
      |s - s'| + |t - t'| ≤ τ → τ ≤ ε / 2 →
      ∀ᶠ n in atTop,
        let X := fun ω => kernelModulus M τ (fun x y => (S n).landscape η s t x y ω)
          (fun x y => (S n).landscape η s' t' x y ω)
        MemLp X (ENNReal.ofReal p) (S n).P ∧
          eLpNorm X (ENNReal.ofReal p) (S n).P ≤ ENNReal.ofReal (C * M ^ 2 * τ ^ (δ / 4)) := by
  classical
  let D := 4 / ε
  let α := δ / (2 + 2 * cStar)
  let β := 3 * δ / 4
  let q := δ / 4
  let τ₀ := (ε / 8) ^ 3 / 2
  have hD1 : 1 ≤ D := (le_div_iff₀ hε).2 (by linarith)
  have hD0 := zero_lt_one.trans_le hD1
  have hβ : 0 ≤ β := by dsimp [β]; linarith [hg.1]
  have hβ' : β ≤ 1 := by dsimp [β]; linarith [hg.2.1, hg.2.2.1]
  have hq : 0 ≤ q := by dsimp [q]; linarith [hg.1]
  have hq' : q ≤ 1 / 3 := by dsimp [q]; linarith [hg.2.1, hg.2.2.1]
  have hα : α ≤ 1 := by
    have hc : 0 ≤ cStar := hg.1.le.trans hg.2.1
    exact (div_le_iff₀ (by positivity)).2 (by linarith [hg.2.1])
  have hp2 : 1 ≤ 2 * p := by linarith
  obtain ⟨B₁, hB₁, henv₁⟩ := envelope_bound hbox hCw hg (p := 1) (ε := ε / 4)
    le_rfl (by positivity) (by linarith)
  obtain ⟨B₂, hB₂, henv₂⟩ := envelope_bound hbox hCw hg (p := 2 * p) (ε := ε / 4)
    hp2 (by positivity) (by linarith)
  let L := 1 + 36 * B₁
  let K := 1 + 36 * B₂
  let C₀ := 6 * D + 8 / ε
  let C₁ := (modulusFactor D * K ^ 2 + 1) * 2 ^ q
  let C₂ := C₀ * K / τ₀ ^ q
  let C := max C₁ C₂
  have hK : 0 < K := by dsimp [K]; positivity
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 < C₁ := mul_pos
    (add_pos_of_nonneg_of_pos (mul_nonneg (modulusFactor_pos D).le (sq_nonneg _)) one_pos)
    (Real.rpow_pos_of_pos two_pos _)
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro S hS M s t s' t' τ hM hst hstD htime hτε
  let X := fun n ω => kernelModulus M τ (fun x y => (S n).landscape η s t x y ω)
    (fun x y => (S n).landscape η s' t' x y ω)
  have hτ : 0 ≤ τ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans htime
  by_cases h0 : τ = 0
  · have hs : s' = s := by
      have hh : |s - s'| = 0 := le_antisymm (by linarith [abs_nonneg (t - t')]) (abs_nonneg _)
      linarith [abs_eq_zero.1 hh]
    have ht : t' = t := by
      have hh : |t - t'| = 0 := le_antisymm (by linarith [abs_nonneg (s - s')]) (abs_nonneg _)
      linarith [abs_eq_zero.1 hh]
    subst s'
    subst t'
    subst τ
    exact Eventually.of_forall fun n => by
      have hx : (fun ω => kernelModulus M 0 (fun x y => (S n).landscape η s t x y ω)
          (fun x y => (S n).landscape η s t x y ω)) = 0 := by
        funext ω
        refine le_antisymm ?_ zero_le
        change kernelModulus M 0 _ _ ≤ (0 : ℝ≥0∞)
        rw [← ENNReal.ofReal_zero]
        apply modulus_le
        intro x y x' y' _ _ _ _ hd
        have hx : x = x' := sub_eq_zero.1 ((norm_eq_zero).1
          (le_antisymm (by linarith [norm_nonneg (y - y')]) (norm_nonneg _)))
        have hy : y = y' := sub_eq_zero.1 ((norm_eq_zero).1
          (le_antisymm (by linarith [norm_nonneg (x - x')]) (norm_nonneg _)))
        subst x'
        subst y'
        simp
      simp [hx]
  have hτ' := hτ.lt_of_ne (Ne.symm h0)
  have hst' : ε / 2 ≤ t' - s' := by
    have hs := le_abs_self (s' - s)
    have ht := le_abs_self (t - t')
    rw [abs_sub_comm s' s] at hs
    linarith
  have hsd := abs_le.1 (show |s - s'| ≤ τ by linarith [abs_nonneg (t - t')])
  have htd := abs_le.1 (show |t - t'| ≤ τ by linarith [abs_nonneg (s - s')])
  have hwidth : t + τ - (s - τ) ≤ D := by
    have hεinv : 1 ≤ 1 / ε := (one_le_div hε).2 hε1
    have hDe : D = 4 * (1 / ε) := by dsimp [D]; ring
    linarith only [hεinv, hDe, hτε, hε1, hstD]
  have hstD₁ : t - s ≤ D := by linarith [hwidth]
  have hstD₂ : t' - s' ≤ D := by linarith only [hwidth, hsd.2, htd.1]
  have hsmall : τ ≤ τ₀ → 2 * τ ≤ (ε / 8) ^ 3 := fun h => by dsimp [τ₀] at h; linarith
  let ρ := 2 * τ
  let u := if τ ≤ τ₀ then cutStart s s' ρ else s
  let v := if τ ≤ τ₀ then cutEnd t t' ρ else t
  let J : Finset ℝ := {s, s', t, t', u, v}
  let I := orderedPairs J
  have hJ (z : ℝ) (hz : z ∈ J) : s - τ ≤ z ∧ z ≤ t + τ := by
    have huv : (s - τ ≤ u ∧ u ≤ t + τ) ∧ (s - τ ≤ v ∧ v ≤ t + τ) := by
      by_cases hh : τ ≤ τ₀
      · obtain ⟨horder, hstart, hend⟩ :=
          time_cut_bounds hε hε1 hst (hρ := show 0 < ρ from by positivity) (hsmall hh)
            (show |s - s'| + |t - t'| ≤ ρ by dsimp [ρ]; linarith)
        rw [show u = cutStart s s' ρ by simp [u, hh], show v = cutEnd t t' ρ by simp [v, hh]]
        have hs₁ := (hstart s (by simp)).1
        have ht₁ := (hend t (by simp)).1
        have hn : 0 ≤ ρ ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · simp only [u, v, ite_eq_right hh]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith only [hsd.2], by linarith only [hsd.1, hst, hε]⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith only [htd.2, hst, hε], by linarith only [htd.1]⟩
    · exact huv.1
    · exact huv.2
  have hDJ (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) : b - a ≤ D :=
    by linarith only [(hJ a ha).1, (hJ b hb).2, hwidth]
  have hIJ (w : ℝ × ℝ) (hw : w ∈ I) : 0 < w.2 - w.1 ∧ w.2 - w.1 ≤ 1 / (ε / 4) := by
    obtain ⟨h₁, h₂, h₃⟩ := mem_orderedPairs.1 hw
    refine ⟨sub_pos.2 h₃, (hDJ w.1 w.2 h₁ h₂).trans_eq ?_⟩
    dsimp [D]
    ring
  have hcard : I.card ≤ 36 := (card_orderedPairs J).trans
    (by change J.card ^ 2 ≤ 6 ^ 2; exact Nat.pow_le_pow_left (six_card s s' t t' u v) _)
  have hjS : s ∈ J := by simp [J]
  have hjS' : s' ∈ J := by simp [J]
  have hjT : t ∈ J := by simp [J]
  have hjT' : t' ∈ J := by simp [J]
  have hjU : u ∈ J := by simp [J]
  have hjV : v ∈ J := by simp [J]
  have hsts : s < t := by linarith
  have hsts' : s' < t' := by linarith
  have hiS : (s, t) ∈ I := mem_orderedPairs.2 ⟨hjS, hjT, hsts⟩
  have hiT : (s', t') ∈ I := mem_orderedPairs.2 ⟨hjS', hjT', hsts'⟩
  let V := fun n => gainEnvelope (S n) η α β I
  have hV : ∀ᶠ n in atTop, Measurable (V n) ∧
      eLpNorm (V n) (ENNReal.ofReal (2 * p)) (S n).P ≤ ENNReal.ofReal K ∧
      eLpNorm (V n) 1 (S n).P ≤ ENNReal.ofReal L := by
    filter_upwards [henv₂ S hS I hIJ, henv₁ S hS I hIJ] with n hn₂ hn₁
    have hc : (I.card : ℝ) ≤ 36 := by exact_mod_cast hcard
    refine ⟨hn₂.1, hn₂.2.trans (ENNReal.ofReal_le_ofReal (by dsimp [K]; gcongr)), ?_⟩
    have hh := hn₁.2.trans (ENNReal.ofReal_le_ofReal (q := L) (by dsimp [L]; gcongr))
    simpa only [ENNReal.ofReal_one] using hh
  have hX : ∀ᶠ n in atTop, Measurable (X n) ∧
      eLpNorm (X n) (ENNReal.ofReal (2 * p)) (S n).P ≤ ENNReal.ofReal (C₀ * M ^ 2 * K) := by
    filter_upwards [hV, eventually_admissible_family hS J] with n hn hspa
    exact crude_modulus_norm hε hM hτ hD1 hα hβ hβ' (by linarith [hst]) hst' hstD₁ hstD₂
      hiS hiT (by linarith) (hspa s t hjS hjT hsts) (hspa s' t' hjS' hjT' hsts') hn.1 hn.2.1
  have hresult : ∀ᶠ n in atTop, eLpNorm (X n) (ENNReal.ofReal p) (S n).P ≤
      ENNReal.ofReal (C * M ^ 2 * τ ^ q) := by
    by_cases hτs : τ ≤ τ₀
    · have hρ : 0 < ρ := by positivity
      have hρ₁ : ρ ≤ 1 := by dsimp [ρ]; linarith
      obtain ⟨huv, hua, hvb⟩ := time_cut_bounds hε hε1 hst hρ (hsmall hτs)
        (show |s - s'| + |t - t'| ≤ ρ by dsimp [ρ]; linarith)
      have huEq : u = cutStart s s' ρ := by simp [u, hτs]
      have hvEq : v = cutEnd t t' ρ := by simp [v, hτs]
      rw [← huEq, ← hvEq] at huv
      rw [← huEq] at hua
      rw [← hvEq] at hvb
      let e := ρ ^ q
      let a := modulusFactor D * M ^ 2 * e
      have he : 0 < e := Real.rpow_pos_of_pos hρ _
      have ha : 0 ≤ a := by
        exact mul_nonneg (mul_nonneg (modulusFactor_pos D).le (sq_nonneg _)) he.le
      have hgood (R : ℝ) (hR : 0 < R) :
          ∀ᶠ n in atTop, ∀ ω : (S n).Ω, V n ω ≤ ENNReal.ofReal R →
            ω ∉ badGridFamily (S n) η J (M + 1) e → X n ω ≤ ENNReal.ofReal a * V n ω ^ 2 := by
        filter_upwards [hS.1.eventually_ge_atTop 1,
          eventually_inv_small hS (by norm_num : 0 < (1 / 8 : ℝ)),
          eventually_inv_small hS (div_pos hτ' (by norm_num : (0 : ℝ) < 16)),
          eventually_inv_small hS he, eventually_admissible_family hS J,
          eventually_grid_family_good hg hS J (show 1 ≤ M + 1 by linarith) he
            (mul_pos hD0 hR).le hα] with n hn hmesh hmesh' herr hspa hgrid ω hv' hbad
        let W := S n
        let V' := (V n ω).toReal
        have hfin : V n ω ≠ ∞ := (hv'.trans_lt ENNReal.ofReal_lt_top).ne
        have hV' : 1 ≤ V' := envelope_real_one_le W η α β I ω hfin
        have hVR : V' ≤ R := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv').trans_eq
          (ENNReal.toReal_ofReal hR.le)
        have hGain (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) :
            weightedGain α (fun x y => W.gain η a b x y ω) ≤
              ENNReal.ofReal (V' * (b - a) ^ β) :=
          gain_le_real_envelope W η (mem_orderedPairs.2 ⟨ha, hb, hab⟩ : (a, b) ∈ I) hab ω hfin
        have hGB (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) :
            weightedGain α (fun x y => W.gain η a b x y ω) ≤ ENNReal.ofReal (D * R) :=
          (hGain a b ha hb hab).trans (ENNReal.ofReal_le_ofReal
            ((mul_le_mul hVR (duration_weight hβ hβ' (sub_pos.2 hab) hD1 (hDJ a b ha hb))
              (Real.rpow_nonneg (sub_nonneg.2 hab.le) _) hR.le).trans_eq (mul_comm _ _)))
        have hm := small_modulus_good W hn hM hD1 hV' hα hg.1.le hβ' hq' hρ hρ₁
          (by linarith) (by linarith) rfl herr hjS hjS' hjT hjT' hjU hjV huv hua hvb
          (by dsimp [ρ]; linarith) hDJ hspa hGain (hgrid ω hbad hGB)
        change X n ω ≤ _
        refine hm.trans_eq ?_
        rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul ha]
        congr 1
        dsimp only [a, e, q, V']
        ring
      filter_upwards [truncate_modulus hS hCw hg hp (show 1 ≤ M + 1 by linarith) he hK.le hX hV J
        ha hgood] with n hn
      refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
      have hpow : ρ ^ q = 2 ^ q * τ ^ q := Real.mul_rpow two_pos.le hτ
      have hm : 1 ≤ M ^ 2 := one_le_pow₀ hM
      have hh : a * K ^ 2 + e ≤ C₁ * M ^ 2 * τ ^ q := by
        calc
          _ ≤ (modulusFactor D * K ^ 2 + 1) * M ^ 2 * ρ ^ q := by
            dsimp only [a, e]
            nlinarith only [le_mul_of_one_le_left he.le hm]
          _ = _ := by dsimp only [C₁]; rw [hpow]; ring
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (Real.rpow_nonneg hτ _))
    · have ht₀ := le_of_lt (lt_of_not_ge hτs)
      have hq₀ := Real.rpow_pos_of_pos hτ₀ q
      have he : 1 ≤ τ ^ q / τ₀ ^ q :=
        (one_le_div hq₀).2 (Real.rpow_le_rpow hτ₀.le ht₀ hq)
      filter_upwards [hX] with n hn
      refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith : p ≤ 2 * p))).trans
        (hn.2.trans (ENNReal.ofReal_le_ofReal ?_))
      calc
        _ ≤ (C₀ * M ^ 2 * K) * (τ ^ q / τ₀ ^ q) := le_mul_of_one_le_right (by positivity) he
        _ = C₂ * M ^ 2 * τ ^ q := by dsimp only [C₂]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (Real.rpow_nonneg hτ _)
  exact hresult.mono (fun _ hn => ⟨hn.trans_lt ENNReal.ofReal_lt_top, hn⟩)

end KPZ.KernelEstimates
