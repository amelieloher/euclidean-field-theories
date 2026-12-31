module

public import SigmaModel.Proofs.Exp.MarkedJet.AffinePower
public import SigmaModel.Proofs.Exp.MarkedJet.FactorJets
public import SigmaModel.Proofs.Exp.MarkedValue.Tests
public import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! # MarkedJet: absolute jets of the profiles and graph chart (L1576) -/

public section

namespace SigmaModel.MarkedJets

open Bg
open scoped Matrix

theorem safe_reciprocal_power :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (B : ℝ) (x : E) (f : E → ℝ),
      C ≤ B → JetPower 8 x B 2 f → f x ∈ Set.Icc (-1 : ℝ) 1 →
      JetPower 8 x B 34 (safeReciprocal ∘ f) := by
  obtain ⟨C, hC, hrec⟩ := safeReciprocal_jet 8
  obtain ⟨D, hD, hcomp⟩ := JetNormComp.proof 8
  refine ⟨max 2 (max C D), le_max_left _ _, ?_⟩
  intro E _ _ B x f hB hf hx
  have hB₂ : 2 ≤ B := (le_max_left _ _).trans hB
  have hB₀ : 0 ≤ B := by linarith
  have hC' : C ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hD' : D ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  refine ⟨(safeReciprocal_smooth 8).comp hf.smooth, ?_⟩
  have hc : 1 + jetNorm 8 (fun y => f y - f x) x ≤ B ^ 4 := by
    have h := (jet_centered 8 x f hf.smooth).trans (mul_le_mul_of_nonneg_left hf.bound zero_le_two)
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ B ^ 2 by nlinarith) (sq_nonneg B)]
  refine (hcomp f safeReciprocal x hf.smooth.contDiffAt
    (safeReciprocal_smooth 8).contDiffAt).trans ?_
  have hpow := pow_le_pow_left₀
    (add_nonneg zero_le_one (JetNormNonneg.proof 8 (fun y => f y - f x) x)) hc 8
  calc
    _ ≤ B * B * (B ^ 4) ^ 8 :=
      mul_le_mul (mul_le_mul hD' ((hrec (f x) hx).trans hC')
        (JetNormNonneg.proof _ _ _) hB₀) hpow (by positivity) (by positivity)
    _ = _ := by ring

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {n m : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')
  (A : Fin m → G' → Skew n) (V : Config G' n) (B : ℝ)

private abbrev JP (d : ℕ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : (Fin m → ℝ) → W) : Prop := JetPower 8 0 B d f

theorem chart_factor_eq (hsmall : X.Kc * X.u ≤ 1 / 4) (hpos : 0 < X.Kc * X.u)
    (x : G) (V : Config G' n) :
    X.cutA (X.turnSq V s.q x) * (inner ℝ (X.parent V x : Amb n) (s.q x))⁻¹ =
      X.cutA (X.turnSq V s.q x) * safeReciprocal (inner ℝ (X.parent V x : Amb n) (s.q x)) := by
  by_cases h : 1 / 2 ≤ inner ℝ (X.parent V x : Amb n) (s.q x)
  · rw [safeReciprocal_eq h]
  · have hd : X.turnSq V s.q x = 2 - 2 * inner ℝ (X.parent V x : Amb n) (s.q x) := by
      unfold StepOn.turnSq
      rw [norm_sub_sq (𝕜 := ℝ), real_inner_comm]
      simp
      ring
    have hu : (2 * X.Kc * X.u) ^ 2 ≤ X.turnSq V s.q x := by
      rw [hd]
      have h₁ : (2 * X.Kc * X.u) ^ 2 ≤ 1 / 4 := by
        rw [show 2 * X.Kc * X.u = 2 * (X.Kc * X.u) by ring]
        nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hsmall)]
      linarith
    have hab : (X.Kc * X.u) ^ 2 < (2 * X.Kc * X.u) ^ 2 := by nlinarith [sq_pos_of_pos hpos]
    have hc := ((RescaledCutoff.proof 0).choose_spec.2 _ _ hab).2.2.2.1 _ hu
    simp [StepOn.cutA, hc]

theorem chosen_norm_le (a : G' → Option Lattice) (Y : G') : ‖X.chosen a s.q Y‖ ≤ 1 := by
  unfold StepOn.chosen
  split
  · simp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases h : ‖X.g.mean (fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n))‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  · simp

omit [AddCommGroup G'] in
theorem rotation_zero (A : Fin m → G' → Skew n) (V : Config G' n) :
    rotateSpins A 0 V = V := by
  funext x
  apply Subtype.ext
  rw [ObsJets.rotateSpins_ambient]
  simp only [Pi.zero_apply]
  have hz : (∑ j : Fin m, (0 : ℝ) • ObsJets.matrixEnd n (A j x)) = 0 :=
    Finset.sum_eq_zero fun j _ => zero_smul ℝ (ObsJets.matrixEnd n (A j x))
  rw [hz, NormedSpace.exp_zero]
  rfl

variable (hB : 2 ≤ B) (hV : ∀ y : G', JetPower 8 (0 : Fin m → ℝ) B 1
  (fun z : Fin m → ℝ => (rotateSpins A z V y : Amb n)))
  (hcut : ∀ (f : (Fin m → ℝ) → ℝ) (a b : ℝ),
    a < b → (b - a)⁻¹ ≤ B ^ 2 → JetPower 8 (0 : Fin m → ℝ) B 4 f →
    JetPower 8 (0 : Fin m → ℝ) B 74 (fun y => Bg.descendingCutoff a b (f y)))

include hB hV in
private theorem squared_chord_power (a : G' → Option Lattice) (Y : G') :
    JP B 4 (fun z => ‖(rotateSpins A z V Y : Amb n) - X.chosen a s.q Y‖ ^ 2) := by
  have hd : JP B 1 (fun _ : Fin m → ℝ => X.chosen a s.q Y) :=
    JetPower.const _ (by simpa using (chosen_norm_le X s a Y).trans (by linarith))
  have h := (hV Y).sub hd hB
  have hh : JP B 4 (fun z => inner ℝ ((rotateSpins A z V Y : Amb n) - X.chosen a s.q Y)
      ((rotateSpins A z V Y : Amb n) - X.chosen a s.q Y)) :=
    JetPower.bilinear (innerSL ℝ) (norm_innerSL_le ℝ) h h (by linarith)
  simpa only [real_inner_self_eq_norm_sq] using hh

private theorem width_inverse_bound {u W B : ℝ} (hu : 0 < u) (hW : 1 ≤ W)
    (hBu : u⁻¹ ≤ B) :
    (W * u) ^ 2 < (2 * W * u) ^ 2 ∧ ((2 * W * u) ^ 2 - (W * u) ^ 2)⁻¹ ≤ B ^ 2 := by
  have hpos : 0 < W * u := mul_pos (by linarith) hu
  have hWu : u ≤ W * u := by simpa using mul_le_mul_of_nonneg_right hW hu.le
  have hwidth : u ^ 2 ≤ (2 * W * u) ^ 2 - (W * u) ^ 2 := by
    have hh := pow_le_pow_left₀ hu.le hWu 2
    nlinarith
  exact ⟨by nlinarith [sq_pos_of_pos hpos], (inv_anti₀ (sq_pos_of_pos hu) hwidth).trans
    (by rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hu.le) hBu 2)⟩

include hB hV hcut in
theorem block_profile_power (a : G' → Option Lattice) (Y : G')
    (hu : 0 < X.u) (hW : 1 ≤ X.W) (hBu : X.u⁻¹ ≤ B) :
    JetPower 8 (0 : Fin m → ℝ) B 74 (fun z =>
      X.profile s.q (rotateSpins A z V) (X.chosen a s.q) (.inr Y)) := by
  obtain ⟨hab, hwidth⟩ := width_inverse_bound hu hW hBu
  exact hcut _ _ _ hab hwidth (squared_chord_power X s A V B hB hV a Y)

include hB hV hcut in
theorem cutB_power (x : G) (hu : 0 < X.u) (hK : 1 ≤ X.Kc) (hBu : X.u⁻¹ ≤ B) :
    JetPower 8 (0 : Fin m → ℝ) B 74 (fun z => X.cutB (X.turnSq (rotateSpins A z V) s.q x)) := by
  have hk : 0 < X.Kc * X.u := mul_pos (by linarith) hu
  have hwidth : X.u ^ 2 ≤ (3 * X.Kc * X.u) ^ 2 - (2 * X.Kc * X.u) ^ 2 := by
    have hku : X.u ≤ X.Kc * X.u := by simpa using mul_le_mul_of_nonneg_right hK hu.le
    nlinarith [pow_le_pow_left₀ hu.le hku 2]
  apply hcut
  · nlinarith [sq_pos_of_pos hk]
  · exact (inv_anti₀ (sq_pos_of_pos hu) hwidth).trans
      (by rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hu.le) hBu 2)
  · exact turn_power X s A V B hB hV x

include hB hV hcut in
theorem chart_power (hrec : ∀ (f : (Fin m → ℝ) → ℝ), JetPower 8 (0 : Fin m → ℝ) B 2 f →
    f 0 ∈ Set.Icc (-1 : ℝ) 1 → JetPower 8 (0 : Fin m → ℝ) B 34 (safeReciprocal ∘ f))
    (x : G) (hu : 0 < X.u) (hK : 1 ≤ X.Kc) (hBu : X.u⁻¹ ≤ B)
    (hsmall : X.Kc * X.u ≤ 1 / 4) :
    JetPower 8 (0 : Fin m → ℝ) B 108 (fun z =>
      X.cutA (X.turnSq (rotateSpins A z V) s.q x) *
        (inner ℝ (X.parent (rotateSpins A z V) x : Amb n) (s.q x))⁻¹) := by
  have hT : JP B 1 (fun z => (X.parent (rotateSpins A z V) x : Amb n)) :=
    hV (X.T.blockOf X.g X.T' x)
  have hq : JP B 1 (fun _ : Fin m → ℝ => (s.q x : Amb n)) :=
    JetPower.const _ (by simpa using (show 1 ≤ B by linarith))
  have hinner : JP B 2 (fun z => inner ℝ (X.parent (rotateSpins A z V) x : Amb n) (s.q x)) :=
    JetPower.bilinear (innerSL ℝ) (norm_innerSL_le ℝ) hT hq (by linarith)
  have hi : inner ℝ (X.parent (rotateSpins A 0 V) x : Amb n) (s.q x) ∈ Set.Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    refine (abs_real_inner_le_norm _ _).trans ?_
    simp
  have hr := hrec _ hinner hi
  have hcutA := cutA_power X s A V B hB hV hcut hu hK hBu x
  have he (z : Fin m → ℝ) :=
    chart_factor_eq X s hsmall (mul_pos (by linarith) hu) x (rotateSpins A z V)
  simp_rw [he]
  exact ⟨hcutA.smooth.mul hr.smooth, by
    rw [show (108 : ℕ) = 74 + 34 from rfl, pow_add]
    exact (JetNormMul.proof 8 _ _ 0 hcutA.smooth.contDiffAt hr.smooth.contDiffAt).trans
      (mul_le_mul hcutA.bound hr.bound (JetNormNonneg.proof _ _ _) (by positivity))⟩

private theorem choice_weight_abs {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (a : G' → Option Lattice) (ha : ∀ Y k, a Y = some k → k ∈ X.g.block)
    (Y : G') : |X.choiceWeight a s.q Y| ≤ 1 := by
  unfold StepOn.choiceWeight
  let t := ‖X.g.mean fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n)‖
  have hψ := (SelectorFlatDeriv.proof.2.1 t)
  split
  · exact (abs_of_nonneg hψ.1).trans_le hψ.2
  · rename_i k hk
    have hk' := ha Y k hk
    have hw := ObsEnergy.grid_weight_nonneg hg k
    let l : X.g.block := ⟨k, hk'⟩
    have hs : (∑ j : X.g.block, X.g.weight j) = 1 := ObsEnergy.grid_weight_sum hg
    have hle : X.g.weight l ≤ ∑ j : X.g.block, X.g.weight j :=
      Finset.single_le_sum (fun j : X.g.block => fun _ => ObsEnergy.grid_weight_nonneg hg j)
        (Finset.mem_univ l)
    have hw' : X.g.weight k ≤ 1 := hle.trans_eq hs
    change |(1 - selector t) * X.g.weight k| ≤ 1
    rw [abs_mul, abs_of_nonneg hw, abs_of_nonneg (sub_nonneg.mpr hψ.2)]
    exact (mul_le_mul (by linarith [hψ.1] : 1 - selector t ≤ 1) hw' hw zero_le_one).trans_eq
      (one_mul 1)

open Classical in
include hB hV hcut in
theorem markTests_jet {C : ℕ → ℝ} (hg : X.g.IsRegular C) (act : Finset (EdgeOf G))
    (a : G' → Option Lattice) (ha : ∀ Y k, a Y = some k → k ∈ X.g.block)
    (hm : ¬ hasOutput s.m) (hu : 0 < X.u) (hW : 1 ≤ X.W) (hBu : X.u⁻¹ ≤ B) :
    let N := (s.B.filter fun Y => X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y))).card
    jetNorm 8 (fun z => X.markTests {s with V := rotateSpins A z V} act a) 0 ≤ B ^ (75 * N) ∧
      (X.markTests {s with V := V} act a = 0 →
        jetNorm 8 (fun z => X.markTests {s with V := rotateSpins A z V} act a) 0 = 0) := by
  classical
  let T := s.B.filter fun Y => X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y))
  let P (Y : G') (z : Fin m → ℝ) :=
    X.profile s.q (rotateSpins A z V) (X.chosen a s.q) (.inr Y)
  let f (Y : G') (z : Fin m → ℝ) :=
    (if Sum.inr (Sum.inl Y) ∈ s.m then 1 - P Y z else P Y z) * X.choiceWeight a s.q Y
  let F := ∏ e ∈ (X.edges s.B).filter (fun e => X.Near s.m 14 (X.T.bondPlace e)),
    if Sum.inl e ∈ s.m then (1 - X.profile s.q V (X.chosen a s.q) (.inl e)) *
      (if e ∈ act ↔ X.u < ‖X.T.diff s.q e‖ then 1 else 0)
    else X.profile s.q V (X.chosen a s.q) (.inl e)
  have hno (e : EdgeOf G') : Sum.inr (Sum.inr e) ∉ s.m := fun h => hm ⟨e, h⟩
  have he : (fun z => X.markTests {s with V := rotateSpins A z V} act a) =
      fun z => F * ∏ Y ∈ T, f Y z := by
    funext z
    simp only [StepOn.markTests, hno, false_and, ite_false, Finset.prod_const_one, mul_one]
    rfl
  have hf (Y : G') : JP B 75 (f Y) := by
    have hp := block_profile_power X s A V B hB hV hcut a Y hu hW hBu
    have ht : JP B 75 (fun z => if Sum.inr (Sum.inl Y) ∈ s.m then 1 - P Y z else P Y z) := by
      by_cases hy : Sum.inr (Sum.inl Y) ∈ s.m
      · simp only [hy, ite_true]
        exact (JetPower.const (d := 1) (1 : ℝ) (by simpa using (show 1 ≤ B by linarith))).sub hp hB
      · simp only [hy, ite_false]
        exact hp.mono (by linarith) (by decide)
    have hh := JetPower.const_smul (e := 0) (X.choiceWeight a s.q Y)
      (by simpa using choice_weight_abs X s hg a ha Y) ht (by linarith)
    simpa [f, smul_eq_mul, mul_comm] using hh
  have hF : |F| ≤ 1 := by
    unfold F
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro e he'
    have hab : (X.u / 4) ^ 2 < (X.u / 2) ^ 2 := by nlinarith [sq_pos_of_pos hu]
    have hp := ((RescaledCutoff.proof 0).choose_spec.2 _ _ hab).2.1 (‖X.T.diff s.q e‖ ^ 2)
    change 0 ≤ X.profile s.q V (X.chosen a s.q) (.inl e) ∧
      X.profile s.q V (X.chosen a s.q) (.inl e) ≤ 1 at hp
    split_ifs with he hact
    · rw [mul_one, abs_of_nonneg (sub_nonneg.mpr hp.2)]
      linarith [hp.1]
    · simp
    · rw [abs_of_nonneg hp.1]
      exact hp.2
  have hprod (Y : G') (hz : f Y 0 = 0) : jetNorm 8 (f Y) 0 = 0 := by
    unfold f at hz ⊢
    by_cases hchoice : X.choiceWeight a s.q Y = 0
    · simp [hchoice, jet_const]
    · have hzero := (mul_eq_zero.mp hz).resolve_right hchoice
      have hs : ContDiff ℝ 8 (fun z => if Sum.inr (Sum.inl Y) ∈ s.m then 1 - P Y z else P Y z) := by
        by_cases hy : Sum.inr (Sum.inl Y) ∈ s.m
        · simp only [hy, ite_true]
          exact contDiff_const.sub (block_profile_power X s A V B hB hV hcut a Y hu hW hBu).smooth
        · simp only [hy, ite_false]
          exact (block_profile_power X s A V B hB hV hcut a Y hu hW hBu).smooth
      have h := jet_smul 8 (0 : Fin m → ℝ) (X.choiceWeight a s.q Y) _ hs
      rw [show (fun z => (if Sum.inr (Sum.inl Y) ∈ s.m then 1 - P Y z else P Y z) *
          X.choiceWeight a s.q Y) = (fun z => X.choiceWeight a s.q Y •
          (if Sum.inr (Sum.inl Y) ∈ s.m then 1 - P Y z else P Y z)) by
        funext z; simp [smul_eq_mul, mul_comm], h]
      suffices hzero' : jetNorm 8 (fun z =>
          if Sum.inr (Sum.inl Y) ∈ s.m then 1 - P Y z else P Y z) 0 = 0 by rw [hzero', mul_zero]
      have hab := (width_inverse_bound hu hW hBu).1
      have hchord := (squared_chord_power X s A V B hB hV a Y).smooth
      by_cases hy : Sum.inr (Sum.inl Y) ∈ s.m
      · simp only [hy, ite_true] at hzero ⊢
        exact cutoff_complement_jet_zero 8 _ _ _ _ hab hchord hzero
      · simp only [hy, ite_false] at hzero ⊢
        exact cutoff_jet_zero 8 _ _ _ _ hab hchord hzero
  have hsm : ContDiff ℝ 8 (fun z => ∏ Y ∈ T, f Y z) :=
    contDiff_prod fun Y _ => (hf Y).smooth
  have hmul : jetNorm 8 (fun z => F * ∏ Y ∈ T, f Y z) 0 =
      |F| * jetNorm 8 (fun z => ∏ Y ∈ T, f Y z) 0 :=
    jet_smul 8 0 F _ hsm
  rw [he, hmul]
  refine ⟨?_, ?_⟩
  · exact (mul_le_of_le_one_left (JetNormNonneg.proof _ _ _) hF).trans
      (jet_prod_power T 8 0 f B 75 (by linarith) (fun Y _ => (hf Y).smooth.contDiffAt)
        (fun Y _ => (hf Y).bound))
  · intro hz
    have hz' : F * ∏ Y ∈ T, f Y 0 = 0 := by
      have hh := congrFun he (0 : Fin m → ℝ)
      rw [rotation_zero] at hh
      rw [← hh, hz]
    rcases mul_eq_zero.mp hz' with hzero | hzero
    · simp [hzero]
    · obtain ⟨Y, hY, hY0⟩ := Finset.prod_eq_zero_iff.mp hzero
      have hprod0 : ∏ Y ∈ T, jetNorm 8 (f Y) 0 = 0 :=
        Finset.prod_eq_zero hY (hprod Y hY0)
      have hb := jet_prod T 8 0 f (fun Y _ => (hf Y).smooth.contDiffAt)
      rw [hprod0] at hb
      rw [le_antisymm hb (JetNormNonneg.proof _ _ _), mul_zero]

end SigmaModel.MarkedJets

