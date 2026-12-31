module

public import SigmaModel.Proofs.Tilt.Intermediate.Descent
public import SigmaModel.Proofs.Tilt.PathGain.Proof
public import SigmaModel.Statements.Tilt.MomentsAssembly
public import SigmaModel.Proofs.Cal.TiltProjection.Proof

/-!
# Gain moments for TiltIntermediate (P2:L5661–5664)
The partial descendant gain is applied with all steps of the interval. Joint-window
stability supplies the bound for the restored tilt via TiltPathGain.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltIntermediate

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}

/-- Clock bounds at a single forward level. -/
theorem level_scale (hCI : r.ChainInput D) (d : Fin (s.J+1)) :
    1 ≤ D.b d.val ∧ (s.H+Cal.depth d)/r.CL ≤ D.b d.val ∧
      D.b d.val ≤ r.CL*(s.H+Cal.depth d) := by
  have hclock := hCI.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 d.val (Nat.lt_succ_iff.mp d.isLt)
  have hb := hCI.2.2.2.2.2.2.2.2.2.1.2.2.1 d.val (Nat.lt_succ_iff.mp d.isLt)
  exact ⟨hs.2.2.2.2.1.trans hb, hclock.2⟩

/-- The gain scale used in the weighted descent. -/
@[expose] noncomputable def gainScale (H M : ℝ) (d : Fin (s.J+1)) : ℝ≥0∞ :=
  ENNReal.ofReal (M*(H+Cal.depth d)^(5/4 : ℝ))

/-- For translated branches from any of the finitely many depths, the two run laws
have the indicated second-moment bound. -/
@[expose] def RunGainBounds (r : Cal.Rules) (H M : ℝ) (N : ℕ) (E : Cal.Reference D true)
    (ik hi : Fin (s.J+1)) (T : Measure (Cal.Run s true)) (G : Finset (Anchor s)) : Prop :=
  ∀ d, ik ≤ d → d ≤ hi → ∀ b : Fin (s.J+1) → Site 0 0,
    (∀ j, d ≤ j → j ≤ hi → b j ∈ offsetBox N) →
    (∀ x ∈ G, ∀ l ∈ stepsIn s d hi, (s.grid hs true l).index
      (placeAt l.castSucc x (b l.castSucc)) = placeAt l.succ x (b l.succ)) →
    let f := fun (x : G) (z : Cal.Run s true) =>
      ENNReal.ofReal (pathGain (hs := hs) r.φ (stepsIn s d hi) (fun j => placeAt j x.val (b j)) z)^2
    (∀ x, (∫⁻ z, f x z ∂E.P) ≤ (gainScale H M d)^2) ∧
      average (fun _ : G => E.Uk ik T) f ≤ (gainScale H M d)^2

private theorem gain_scale_sq {K H : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hCI : r.ChainInput D) (hsH : s.H = H) (d hi : Fin (s.J+1)) :
    ENNReal.ofReal (K*(D.b d.val/D.b hi.val)^(5/4 * (2:ℝ)) + 1) ≤
      (gainScale H ((K+1)*(max 1 r.CL)^(5/4 : ℝ)) d)^2 := by
  let X := max 1 r.CL * (H + Cal.depth d)
  have hXd : 1 ≤ H+(Cal.depth d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (Cal.depth d)]
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hXd
  have hd₁ := (level_scale hCI d).1
  have hhi := (level_scale hCI hi).1
  have hb : D.b d.val / D.b hi.val ≤ X := by
    calc
      _ ≤ D.b d.val := div_le_self (by linarith) hhi
      _ ≤ r.CL * (H+Cal.depth d) := hsH ▸ (level_scale hCI d).2.2
      _ ≤ X := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hp := Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith)) hb
    (by norm_num : (0:ℝ) ≤ 5/4 * (2:ℝ))
  have hXX : 1 ≤ X ^ (5/4 * (2:ℝ)) := Real.one_le_rpow hX (by norm_num)
  have hXX0 : 0 ≤ X ^ (5/4 * (2:ℝ)) := by positivity
  have hscalar : K*(D.b d.val/D.b hi.val)^(5/4 * (2:ℝ)) + 1 ≤
      (K+1)^2 * X^(5/4 * (2:ℝ)) := by
    calc
      _ ≤ K * X^(5/4 * (2:ℝ)) + X^(5/4 * (2:ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hp (by linarith)) hXX
      _ = (K+1)*X^(5/4 * (2:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hXX0
  unfold gainScale
  rw [← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hscalar.trans_eq ?_)
  rw [Real.rpow_mul (zero_le_one.trans hX), Real.rpow_two]
  dsimp only [X]
  rw [Real.mul_rpow (by positivity) (by linarith : 0 ≤ H + (Cal.depth d : ℝ))]
  ring

/-- Gain bounds at a common fine depth, uniformly for every intermediate branch. -/
theorem uniform_run_gains (hGain : TiltPathGain.Stmt) :
    Tilt.ForLargeRules fun r =>
      ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ M : ℝ, 1 ≤ M ∧
      ∀ (i k N : ℕ), i < k →
        UniformTilts r H k fun s hs _ E hk T o h =>
          ∀ hi : i ≤ s.J, RunGainBounds (hs := hs) r H M N E
            (Cal.levelAt s k hk) (Cal.levelAt s i hi) T (square o h) := by
  refine forLargeRules_mono (fun r _ h => ?_) hGain
  obtain ⟨H₀, hH₀, h⟩ := h
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  obtain ⟨K, hK, hg⟩ := h H hH 2 (by norm_num)
  let M := (K+1)*(max 1 r.CL)^(5/4 : ℝ)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith)
    (Real.one_le_rpow (le_max_left _ _) (by norm_num))
  refine ⟨M, hM, fun i k N hik => ?_⟩
  let S := Finset.Ioc i k
  let P := fun t (s : Schedule) (hs : s.Valid) (D : Chain s hs) (E : Cal.Reference D true)
      (hk : k ≤ s.J) (T : Measure (Cal.Run s true)) (o : Anchor s) (h : ℕ) =>
    ∀ (ht : t ≤ s.J) (hi : i ≤ s.J),
    let ik := Cal.levelAt s k hk
    let lo := Cal.levelAt s t ht
    let hi := Cal.levelAt s i hi
    let G := square o h
    ∀ b : Fin (s.J+1) → Site 0 0, (∀ j, lo ≤ j → j ≤ hi → b j ∈ offsetBox N) →
    (∀ x ∈ G, ∀ l ∈ stepsIn s lo hi, (s.grid hs true l).index
      (placeAt l.castSucc x (b l.castSucc)) = placeAt l.succ x (b l.succ)) →
    let f := fun (x : G) (z : Cal.Run s true) =>
      ENNReal.ofReal (pathGain (hs := hs) r.φ (stepsIn s lo hi)
        (fun j => placeAt j x.val (b j)) z)^2
    (∀ x, (∫⁻ z, f x z ∂E.P) ≤ (gainScale H M lo)^2) ∧
      average (fun _ : G => E.Uk ik T) f ≤ (gainScale H M lo)^2
  have hP (t : ℕ) (ht : t ∈ S) : UniformTilts r H k (P t) := by
    obtain ⟨hit, htk⟩ := Finset.mem_Ioc.mp ht
    obtain ⟨h₀, β₀, ε, hh₀, hβ₀, hε, hG⟩ :=
      hg i t hit N 1 one_pos k htk
    refine ⟨h₀, β₀, ε, hh₀, hβ₀, hε, ?_⟩
    intro s hs D hsH hβ hk E hE hO o h hh hside T hT hkl htJ hiJ
    dsimp only [P]
    intro b hb hparent
    let lo := Cal.levelAt s t htJ
    let hi := Cal.levelAt s i hiJ
    let G := square o h
    let I := stepsIn s lo hi
    have hG' := hG s hs D hsH hβ hiJ E hE hO o h hh hside T hkl hk htJ I
      (Finset.Subset.rfl) b hb hparent
    dsimp only at hG'
    simp only [I, lo, hi, Nat.add_sub_cancel, pow_one, ENNReal.rpow_two] at hG'
    have hscale := gain_scale_sq hK (hH₀.trans hH) hE.1 hsH lo hi
    refine ⟨fun x => (hG'.1 x.val x.property).trans ?_, ?_⟩
    · exact (ENNReal.ofReal_le_ofReal (by linarith : K*(D.b lo.val/D.b hi.val)^(5/4*(2:ℝ))
        ≤ K*(D.b lo.val/D.b hi.val)^(5/4*(2:ℝ)) + 1)).trans hscale
    · simpa only [average, Fintype.card_coe, placeAt] using hG'.2.trans hscale
  obtain ⟨h₀, β₀, ε, hh₀, hβ₀, hε, hG⟩ := Tilt.MomentsAsm.uniformTilts_finset S P hP
  refine ⟨h₀, β₀, ε, hh₀, hβ₀, hε, ?_⟩
  intro s hs D hsH hβ hk E hE hO o h hh hside T hT hkl hiJ d hdk hdi b hb hp
  let hi := Cal.levelAt s i hiJ
  by_cases he : d = hi
  · subst d
    dsimp only [hi]
    have hs1 : 1 ≤ H + (Cal.depth (Cal.levelAt s i hiJ) : ℝ) :=
      le_add_of_nonneg_right (Nat.cast_nonneg _) |>.trans' (hH₀.trans hH)
    have hU : 1 ≤ gainScale H M (Cal.levelAt s i hiJ) := by
      simpa only [ENNReal.ofReal_one, gainScale] using ENNReal.ofReal_le_ofReal
        (one_le_mul_of_one_le_of_one_le hM (Real.one_le_rpow hs1 (by norm_num : (0:ℝ) ≤ 5/4)))
    have hEP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
    have hT' : T ≪ E.P :=
      (InformationTheory.klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl)).1
    have hUk : IsProbabilityMeasure (E.Uk (Cal.levelAt s k hk) T) :=
      (CalTiltProjection.proof r s hs D E hE T hT hT' _).2.1
    have hbound : (1:ℝ≥0∞) ≤ (gainScale H M (Cal.levelAt s i hiJ))^2 :=
      one_le_pow₀ hU
    simp only [TiltPathExpand.steps_self, pathGain, Finset.prod_empty, ENNReal.ofReal_one,
      one_pow, lintegral_one, measure_univ, average, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨fun _ => hbound, (ENNReal.div_self_le_one).trans hbound⟩
  · let t := Cal.depth d
    have ht : t ∈ S := by
      have hlt : d < hi := lt_of_le_of_ne hdi he
      change d.val < s.J-i at hlt
      change s.J-k ≤ d.val at hdk
      refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩ <;> dsimp only [t, Cal.depth] <;> omega
    have htJ : t ≤ s.J := Nat.sub_le _ _
    have heq : Cal.levelAt s t htJ = d := by
      apply Fin.ext
      change s.J-(s.J-d.val) = d.val
      have := d.isLt
      omega
    have hh' := hG s hs D hsH hβ hk E hE hO o h hh hside T hkl t ht htJ hiJ
    dsimp only [P] at hh'
    rw [heq] at hh'
    exact hh' b hb hp

end SigmaModel.TiltIntermediate
