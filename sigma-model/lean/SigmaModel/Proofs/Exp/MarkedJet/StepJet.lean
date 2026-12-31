module

public import SigmaModel.Proofs.Exp.MarkedJet.MarkedProduct
public import SigmaModel.Proofs.Exp.MarkedJet.AffineBudget
public import SigmaModel.Proofs.Exp.MarkedJet.Budget
public import SigmaModel.Proofs.Obs.Jets.JetCalculus

/-! # MarkedJet: the compulsory factor estimate at a regular step (L1566–L1577) -/

public section

namespace SigmaModel.MarkedJets

open Classical Finset MarkedValue Bg
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {s : StepState n G G'}
variable {act : Finset (EdgeOf G)} {A : G' → Option Lattice}

private theorem reference_member (X : StepData) (x : Lattice) :
    x ∈ planeBall x (3 * X.range + 3) := by
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    change x i - (⌈(3 : ℝ) * X.range + 3⌉₊ : ℤ) ≤ x i
    omega
  · intro i
    change x i ≤ x i + (⌈(3 : ℝ) * X.range + 3⌉₊ : ℤ)
    omega
  · simp [euclNorm]
    positivity

private theorem norm_constants {K Kp D : ℝ} (hn : 1 ≤ n) (hKp : 1 ≤ Kp)
    (hKn : (n : ℝ) * Kp ≤ K)
    (hd : IsSiteDist X.T.dist D) (hd' : IsSiteDist Periods.plane.dist D)
    (hP : IsWindowPrecision X.prec X.T.dist Kp⁻¹ Kp Kp⁻¹ X.range)
    (hP' : IsWindowPrecision ((X.cutO.fold Periods.plane Periods.plane).gram
      Periods.plane.step X.S.c₀) Periods.plane.dist Kp⁻¹ Kp Kp⁻¹ X.range) :
    (∀ x : G, |X.nuFree n (X.T.lift x)| ≤ K) ∧
      ∀ x ∈ X.free s.B s.m, |X.nu s.B s.m x| ≤ K := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith
  have hc' : ((n : ℝ) - 1) / 2 ≤ n := by linarith
  have h (v : ℝ) (hv : |v| ≤ Kp) : |((n : ℝ) - 1) / 2 * v| ≤ K := by
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul hc' hv (abs_nonneg _) (Nat.cast_nonneg _)).trans hKn
  exact ⟨fun x => h _ (window_log_bound hKp hd' hP' (Nat.cast_nonneg _)
      (reference_member X.toStepData _)), fun x hx => h _ (window_log_bound hKp hd hP
      (Nat.cast_nonneg _) hx)⟩

private theorem bare_gain {K Kp D : ℝ} {m : ℕ}
    (hn : 3 ≤ n) (hK : 1 ≤ K) (hKp : 1 ≤ Kp) (hKn : (n : ℝ) * Kp ≤ K)
    (hDK : D * 24 ^ 2 ≤ K) (hD : 0 ≤ D) (hvolK : volumeConst n ≤ K)
    (hsideK : (X.g.side : ℝ) ≤ K) (hg : X.g.IsLawful) (_hc : X.T.IsCoarse X.g X.T')
    (hd : IsSiteDist X.T.dist D) (hd' : IsSiteDist Periods.plane.dist D)
    (hp : IsWindowPrecision X.prec X.T.dist Kp⁻¹ Kp Kp⁻¹ X.range)
    (hp' : IsWindowPrecision ((X.cutO.fold Periods.plane Periods.plane).gram
      Periods.plane.step X.S.c₀) Periods.plane.dist Kp⁻¹ Kp Kp⁻¹ X.range)
    (h : X.toStepData.IsLarge (m + 4) (1000 * K ^ 4)) (hlog : Real.log X.b ≤ X.M + 2)
    (henergy : K⁻¹ / 2 * X.u ^ 2 * s.m.card ≤ X.assigned s A) :
    (gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card * Real.exp (markedExponent X s A) ≤
      Real.exp (-X.p ^ 2 / (16 * K) * s.m.card) := by
  have hM : 20 * (X.g.side : ℝ) ≤ X.M :=
    (mul_le_mul_of_nonneg_left hsideK (by norm_num)).trans (range_large hK h)
  have hside : (X.g.side : ℝ) ≤ X.M := by linarith [Nat.cast_nonneg (α := ℝ) X.g.side]
  have hb : 0 < X.b := zero_lt_one.trans_le h.normal.strength
  obtain ⟨hconst, hwin⟩ := norm_constants (s := s) (by omega) hKp hKn hd hd' hp hp'
  let J := K * (X.M : ℝ) ^ 2 * s.m.card
  let B := volumeConst n * (1 + (X.M : ℝ))
  have hcount (S : Finset G) (t : ℝ) (ht : t ≤ 20) :
      ((S.filter fun x => X.Near s.m t (X.T.sitePlace x)).card : ℝ) ≤ J :=
    (site_count (s := s) hd hD hg hside S ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDK (sq_nonneg _))
        (Nat.cast_nonneg _))
  have hf : ((X.fixed s.B s.m).card : ℝ) ≤ J := hcount (X.sites s.B) 3 (by norm_num)
  have hvol := log_gaussVol_bound (by omega : 1 ≤ n) h.normal.strength (Nat.cast_nonneg _) hlog
  have hB : 0 ≤ B := mul_nonneg (volumeConst_pos n).le (by positivity)
  have hM₁ : (1 : ℝ) ≤ X.M := by linarith [range_large hK h]
  have hBK : B ≤ K * (1 + (X.M : ℝ)) := mul_le_mul_of_nonneg_right hvolK (by positivity)
  have hcost : (B + 3 * K + 1) * J ≤ X.p ^ 2 / (16 * K) * s.m.card := by
    have h₁ : B + 3 * K + 1 ≤ 10 * K * (X.M : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hM₁)]
    calc
      _ ≤ (10 * K * X.M) * J := mul_le_mul_of_nonneg_right h₁ (by dsimp [J]; positivity)
      _ = (10 * K ^ 2 * (X.M : ℝ) ^ 3) * s.m.card := by dsimp [J]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (volume_absorb hK h) (Nat.cast_nonneg _)
  have he₁ := mul_le_mul_of_nonneg_left henergy hb.le
  have he₂ := mul_le_mul_of_nonneg_right (strength_gain h)
    (show 0 ≤ K⁻¹ / 8 * s.m.card by positivity)
  have he₃ : X.p ^ 2 / (8 * K) * s.m.card ≤ X.b * X.assigned s A := by
    calc
      _ = X.p ^ 2 * (K⁻¹ / 8 * s.m.card) := by ring
      _ ≤ _ := he₂
      _ = X.b * (K⁻¹ / 2 * X.u ^ 2 * s.m.card) := by ring
      _ ≤ _ := he₁
  have hbare := bare_factor_bound (A := A) hb (by omega) hB (zero_le_one.trans hK)
    hvol hconst hwin hf (hcount _ 4 (by norm_num)) (hcount _ 14 (by norm_num)) he₃ hcost
  have hvolpos := gaussVol_pos (by omega : 0 < n) hb
  have hnonneg : 0 ≤ (gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card *
      Real.exp (markedExponent X s A) :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hvolpos.le) _) (Real.exp_pos _).le
  exact (le_mul_of_one_le_right hnonneg (Real.one_le_exp (by positivity))).trans hbare

private theorem inverse_u_budget {K : ℝ} {m : ℕ}
    (hK : 2 ≤ K) (h : X.IsLarge (m + 4) (1000 * K ^ 4)) :
    X.u⁻¹ ≤ K * X.b * X.big := by
  have hb := zero_lt_one.trans_le h.normal.strength
  have heps : 0 < X.eps := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have hε : X.eps ≤ 2 * X.u :=
    (le_mul_of_one_le_right heps.le h.one_le_p).trans h.window.1
  have he : X.eps / 2 ≤ X.u := by linarith
  have hinv := inv_anti₀ (div_pos heps two_pos) he
  have hs : √X.b ≤ X.b := by
    exact (Real.sqrt_le_iff).mpr ⟨hb.le, by nlinarith only [h.normal.strength]⟩
  have he' : (X.eps / 2)⁻¹ = 2 * √X.b := by simp [StepData.eps, inv_div]
  rw [he'] at hinv
  exact hinv.trans ((mul_le_mul_of_nonneg_left hs zero_le_two).trans
    (by linarith only [mul_le_mul_of_nonneg_right hK hb.le,
      mul_le_mul_of_nonneg_left h.normal.big (show 0 ≤ K * X.b by positivity)]))

private theorem output_spin_budget {m : ℕ} (R : Fin m → G' → Skew n) (hm : m ≤ 8)
    (hU : 0 ≤ X.u') (hU' : X.u' ≤ 1) (B : ℝ) (hB : 1000000000 ≤ B)
    (hR : ∀ j x v, ‖Matrix.toEuclideanLin (R j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
    (y : G') :
    JetPower 8 (0 : Fin m → ℝ) B 1 (fun z => (rotateSpins R z s.V y : Amb n)) := by
  refine ⟨rotation_smooth R s.V y, ?_⟩
  rw [pow_one]
  refine (jet_of_derivative_bound 8 _ _ (8 ^ 8) (fun j hj => ?_)).trans ?_
  · refine (rotation_derivative R s.V y X.u' hU (fun k v => hR k y v) j).trans ?_
    have hh : (m : ℝ) * X.u' ≤ 8 := (mul_le_of_le_one_right (Nat.cast_nonneg _) hU').trans
      (by exact_mod_cast hm)
    exact (pow_le_pow_left₀ (by positivity) hh _).trans (pow_le_pow_right₀ (by norm_num) hj)
  · norm_num
    linarith

private theorem mixed_derivative_bound {i : ℕ} (hi : i ≤ 8)
    (f : (Fin i → ℝ) → ℝ) :
    ‖iteratedFDeriv ℝ i f 0 (fun j => Pi.single j 1)‖ ≤
      (Nat.factorial 8 : ℝ) * jetNorm 8 f 0 := by
  have hnorm := ObsJets.norm_iterated_le_jet hi f 0
  have hfac : (i.factorial : ℝ) ≤ Nat.factorial 8 := by exact_mod_cast Nat.factorial_le hi
  have hprod : ∏ j : Fin i, ‖(Pi.single j (1 : ℝ) : Fin i → ℝ)‖ ≤ 1 := by
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro j hj
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => by
      by_cases h : l = j <;> simp [h]
  calc
    _ ≤ ‖iteratedFDeriv ℝ i f 0‖ * ∏ j : Fin i, ‖(Pi.single j (1 : ℝ) : Fin i → ℝ)‖ :=
      (iteratedFDeriv ℝ i f 0).le_opNorm _
    _ ≤ ‖iteratedFDeriv ℝ i f 0‖ := mul_le_of_le_one_right (norm_nonneg _) hprod
    _ ≤ (i.factorial : ℝ) * jetNorm 8 f 0 := hnorm
    _ ≤ (Nat.factorial 8 : ℝ) * jetNorm 8 f 0 :=
      mul_le_mul_of_nonneg_right hfac (JetNormNonneg.proof _ _ _)

/-- The fixed-step mixed derivative estimate used in the uniform assembly. -/
theorem step_jet {K Ke Ks Kp D C Cexp : ℝ} {m : ℕ}
    (hn : 3 ≤ n) (hK : 1000000000 ≤ K) (hKe : 1 ≤ Ke) (hKs : 1 ≤ Ks) (hKp : 1 ≤ Kp)
    (hEK : Ke ≤ K) (hSK : Ks ≤ K) (hKn : (n : ℝ) * Kp ≤ K)
    (hDK : D * 24 ^ 2 ≤ K) (hD : 0 ≤ D)
    (hvolK : volumeConst n ≤ K) (hCK : C ≤ K)
    (hKcK : X.Kc ≤ K) (hKc : 2 * C + 2 * X.W < X.Kc) (hW : 1 ≤ X.W)
    (hC : 0 ≤ C) (hsideK : (X.g.side : ℝ) ≤ K)
    (hRK : X.S.rStar ≤ K) (hRstar : 0 < X.S.rStar)
    (hc₀ : 0 ≤ X.S.c₀) (hc₁ : X.S.c₀ ≤ 1) (hds : 0 ≤ X.S.dStar) (hds₁ : X.S.dStar ≤ 1)
    {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hC' : A₀ 0 * X.g.side ≤ C)
    (hc : X.T.IsCoarse X.g X.T') (hd : IsSiteDist X.T.dist D)
    (hd' : IsSiteDist Periods.plane.dist D)
    (hp : IsWindowPrecision X.prec X.T.dist Kp⁻¹ Kp Kp⁻¹ X.range)
    (hp' : IsWindowPrecision ((X.cutO.fold Periods.plane Periods.plane).gram
      Periods.plane.step X.S.c₀) Periods.plane.dist Kp⁻¹ Kp Kp⁻¹ X.range)
    (h : X.toStepData.IsLarge (m + 4) (1000 * K ^ 4))
    (hlog : Real.log X.b ≤ X.M + 2)
    (hE : X.IsMarked s A → Ke⁻¹ * X.u ^ 2 * s.m.card ≤ X.unselected s A)
    (hSq : ∀ o : G', let U := wide X.g X.T' X.M 1 {o}
      U ⊆ s.B → X.IsGood s U → X.IsSmall s U →
      (∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ U →
        X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2) →
      ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
        JetAt 8 X.u' (fun V => X.rowRest {s with V := V} h) s.V (Ks * X.big ^ m * X.u ^ 4))
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block) (hplaced : X.IsPlaced s)
    (hgood : X.IsGoodAtMarks s)
    (hout : hasOutput s.m → ∀ k ∈ s.m, X.IsTested s (X.supp (StepOn.markLabel k)))
    (hm : ¬ hasOutput s.m)
    (hRegKer : ∀ B, K ≤ B → RegionalKernelBudget X s.B B)
    (hAff : ∀ B, K ≤ B → AffineBudget X s B)
    (hcut : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (x : E) (B : ℝ) (f : E → ℝ) (a b : ℝ),
      K ≤ B → a < b → (b - a)⁻¹ ≤ B ^ 2 → JetPower 8 x B 4 f →
      JetPower 8 x B 74 (fun y => Bg.descendingCutoff a b (f y)))
    (hrec : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (B : ℝ) (x : E) (f : E → ℝ), K ≤ B → JetPower 8 x B 2 f →
      f x ∈ Set.Icc (-1 : ℝ) 1 → JetPower 8 x B 34 (safeReciprocal ∘ f))
    (hCexp : 0 < Cexp) (hCexpK : Cexp ≤ K)
    (hExp : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → ℝ) (x : E), ContDiffAt ℝ 8 f x →
      jetNorm 8 (Real.exp ∘ f) x ≤ Cexp * Real.exp (f x) *
        (1 + jetNorm 8 (fun z => f z - f x) x) ^ 8) :
    JetAt 8 X.u' (fun V => X.marked {s with V := V} act A) s.V
      (Real.exp (-X.p ^ 2 / (32 * K) * s.m.card)) := by
  by_cases hs : s.m = ∅
  · simpa [hs] using marked_empty_jet X s act A hs
  have hj : 1 ≤ s.m.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  have hK₁ : 1 ≤ K := by linarith only [hK]
  have hu := h.ratioU.1
  have hKc₁ : 1 ≤ X.Kc := by linarith only [hW, hC, hKc]
  have hKu : 0 < X.Kc * X.u := mul_pos (zero_lt_one.trans_le hKc₁) hu
  have hsmall := (mul_le_mul_of_nonneg_right hKcK hu.le).trans (u_small hK₁ h)
  have hu' : X.u' ≤ 1 := by
    have hh : X.u ≤ 1 / 4 := (le_mul_of_one_le_left hu.le hK₁).trans (u_small hK₁ h)
    linarith only [hh, h.ratioU.2.2]
  have hu'₀ : 0 ≤ X.u' := hu.le.trans h.ratioU.2.1
  have hb := zero_lt_one.trans_le h.normal.strength
  let B₀ := K * X.b * X.big
  let B := B₀ * (1 + (s.m.card : ℝ))
  have hK₀B : K ≤ B₀ := by
    have hh := one_le_mul_of_one_le_of_one_le h.normal.strength h.normal.big
    dsimp [B₀]
    rw [mul_assoc]
    exact le_mul_of_one_le_right (zero_le_one.trans hK₁) hh
  have hB₀B : B₀ ≤ B := by
    dsimp [B]
    exact le_mul_of_one_le_right (zero_le_one.trans (by linarith only [hK, hK₀B]))
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hKB := hK₀B.trans hB₀B
  have hB₀ : 2 ≤ B₀ := by linarith only [hK, hK₀B]
  have hB : 2 ≤ B := by linarith only [hB₀, hB₀B]
  have hM : 20 * (X.g.side : ℝ) ≤ X.M :=
    (mul_le_mul_of_nonneg_left hsideK (by norm_num)).trans (range_large hK₁ h)
  have hside : (X.g.side : ℝ) ≤ X.M := by linarith only [hM, Nat.cast_nonneg (α := ℝ) X.g.side]
  have hB₀u := inverse_u_budget (by linarith : 2 ≤ K) h
  have hBu := hB₀u.trans hB₀B
  have hsqrt : |√X.S.c₀| ≤ B := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hh : √X.S.c₀ ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hc₁⟩
    exact hh.trans (by linarith only [hB])
  have hc₀' : |X.S.c₀| ≤ B := by rw [abs_of_nonneg hc₀]; linarith only [hc₁, hB]
  have hds' : |X.S.dStar| ≤ B := by rw [abs_of_nonneg hds]; linarith only [hds₁, hB]
  have hU : |X.u| ≤ B := by
    rw [abs_of_pos hu]
    linarith only [h.ratioU.2.1, hu', hB]
  have hbB : |X.b| ≤ B := by
    rw [abs_of_pos hb]
    refine (le_mul_of_one_le_left hb.le hK₁).trans ?_
    exact (le_mul_of_one_le_right (by positivity) h.normal.big).trans hB₀B
  have hMB : 100 * ((X.M : ℝ) + 1) ≤ B := by
    have hbig : (X.M : ℝ) + 1 ≤ X.big := by unfold StepData.big; linarith only [h.one_le_p]
    calc
      _ ≤ K * X.big := mul_le_mul (by linarith only [hK]) hbig (by positivity)
        (zero_le_one.trans hK₁)
      _ ≤ B₀ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hK₁)
        h.normal.strength) (zero_le_one.trans h.normal.big)
      _ ≤ _ := hB₀B
  have hjB : (s.m.card : ℝ) ≤ B := by
    dsimp [B]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (one_le_two.trans hB₀))
  refine ⟨fun i R => ?_, fun i hi R hR => ?_⟩
  · exact marked_smooth X R s.V hg hc s act A hm hKu
      (by rw [mul_assoc]; nlinarith only [hKu, hsmall]) 0
  · have hV₀ (y : G') := output_spin_budget (s := s) R hi hu'₀ hu'
      B₀ (hK.trans hK₀B) hR y
    have hV (y : G') : JetPower 8 (0 : Fin i → ℝ) B 1
        (fun z => (rotateSpins R z s.V y : Amb n)) := by
      refine ⟨(hV₀ y).smooth, (hV₀ y).bound.trans ?_⟩
      simpa using hB₀B
    have hct₀ := hcut (0 : Fin i → ℝ) B₀
    have hct := hcut (0 : Fin i → ℝ) B
    have hcutA (x : G) := cutA_power X s R s.V B hB hV
      (fun f a b hab hwidth hf => hct f a b hKB hab hwidth hf) hu hKc₁ hBu x
    have hAss := assigned_power X s R s.V B hB hV hg hc hsqrt (hRegKer B hKB)
      (hAff B hKB) hcutA A hm hc₀' hds' hU
      (fun Y => (chosen_norm_le X s A Y).trans (by linarith))
      (assigned_count_budget X s B hg.lawful hc (by linarith only [hK, hKB])
        hMB hjB)
    have hchart₀ := chart_power X s R s.V B₀ hB₀ hV₀
      (fun f a b hab hwidth hf => hct₀ f a b hK₀B hab hwidth hf)
      (fun f hf hx => hrec B₀ 0 f hK₀B hf hx)
    have hcut₀ := cutB_power X s R s.V B₀ hB₀ hV₀
      (fun f a b hab hwidth hf => hct₀ f a b hK₀B hab hwidth hf)
    have htest := markTests_jet X s R s.V B₀ hB₀ hV₀
      (fun f a b hab hwidth hf => hct₀ f a b hK₀B hab hwidth hf) hg act A hA hm hu hW hB₀u
    have hbare (ht : X.markTests s act A ≠ 0) :=
      bare_gain hn hK₁ hKp hKn hDK hD hvolK hsideK hg.lawful hc hd hd' hp hp' h hlog
        (assigned_gain hK₁ hKe hKs hEK hSK hDK hD hCK hKcK hKc (by linarith only [hW])
          hsideK hRK hRstar hc₀ hg hC' hc hd h hE hSq hA hplaced hgood hout ht)
    let N := (s.B.filter fun Y => X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y))).card
    let J := ((X.free s.B s.m).filter fun x => X.Near s.m 14 (X.T.sitePlace x)).card
    let J' := ((X.free s.B s.m).filter fun x => X.Near s.m 20 (X.T.sitePlace x)).card
    let L := K * (X.M : ℝ) ^ 2 * s.m.card
    have hDK' : D * 24 ^ 2 * (X.M : ℝ) ^ 2 * s.m.card ≤ L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDK (sq_nonneg _))
        (Nat.cast_nonneg _)
    have hN : (N : ℝ) ≤ L :=
      (block_count (s := s) hd hD hg.lawful hc hside s.B (t := 14) (by norm_num)).trans hDK'
    have hJ : (J : ℝ) ≤ L :=
      (site_count (s := s) hd hD hg.lawful hside _ (t := 14) (by norm_num)).trans hDK'
    have hJ' : (J' : ℝ) ≤ L :=
      (site_count (s := s) hd hD hg.lawful hside _ (t := 20) (by norm_num)).trans hDK'
    have hk : ((75 * N + 108 * J + 74 * J' : ℕ) : ℝ) ≤ 257 * K * (X.M : ℝ) ^ 2 * s.m.card := by
      push_cast
      rw [show 257 * K * (X.M : ℝ) ^ 2 * s.m.card = 257 * L by dsimp [L]; ring]
      linarith only [hN, hJ, hJ']
    have hdecay := decay_budget (show 100 ≤ K by linarith only [hK]) hj h hlog hk
    have hfact : (Nat.factorial 8 : ℝ) ≤ B :=
      (by norm_num : (Nat.factorial 8 : ℝ) ≤ 1000000000).trans (hK.trans hKB)
    have hfinal := marked_product_jet X s R s.V B₀ B K Cexp A act hm hB₀ hB hCexp
      (hCexpK.trans hKB) (fun f x hf => hExp f x hf) hbB hfact (by omega) hb hAss
      (fun x => hchart₀ x hu hKc₁ hB₀u hsmall)
      (fun x => hcut₀ x hu hKc₁ hB₀u) htest hbare hdecay
    exact (mixed_derivative_bound hi _).trans hfinal

end SigmaModel.MarkedJets

