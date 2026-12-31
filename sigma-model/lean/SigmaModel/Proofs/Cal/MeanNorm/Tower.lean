module

public import SigmaModel.Proofs.Cal.MeanNorm.Window
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Spin.Means.Closed.SpinMeanCloseness
public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Mob.Nested.HarmonicMean
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms
public import SigmaModel.Proofs.Mob.Telescope.Window
public import SigmaModel.Proofs.Tools.Chain.Setup

/-!
# The mean length of the microscopic block spin, P2:L5097–5103
The tower of Paper 1 is stopped at a strength `Hp` fixed by the rules, and its spin means bound the
length of the normalized mean of a block of side `L^i` on the torus. The strength of the tower at
level `i` differs from any strength `b` with `Φ(b) = Φ(β) - i log L + O(1)` by a constant.
-/

public section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace SigmaModel.CalMeanNorm

/-- The spin means of Paper 1 on the history law, read on the torus law at level zero. -/
private theorem transfer {n L i : ℕ} [NeZero L] (hn : 3 ≤ n) (g : ℕ → StepGrid) (Ag : ℕ → ℝ)
    (b B : ℕ → ℝ) (β Z C : ℝ) (Y : Lattice) (t : ℕ) [NeZero t]
    (hcompat : (rectChain (towerSide L t i) (towerSide L t i)).IsCompatible g i)
    (hreg : ∀ k < i, (g k).IsRegular Ag ∧ 0 < b k)
    (hZ : spinAmplitude n 1 (B 0) (B i) = Z)
    (h : eLpNorm (fun q => ‖spinMeanHarmonic 1 0 (L ^ i) (spinAmplitude n 1 (B 0) (B i))
        (rectChain (towerSide L t i) (towerSide L t i)) Y none (q 0)‖ - 1) 2
      ((rectChain (towerSide L t i) (towerSide L t i)).locHistoryLaw (n := n) g b β i) ≤
        ENNReal.ofReal C)
    (R : ℕ) [NeZero R] (hR : R = L ^ i * t) :
    eLpNorm (fun q => ‖mobMean Z (square (t := R) (w := R)
        (((((L ^ i : ℕ) : ℤ) * Y 0 : ℤ) : ZMod R),
          ((((L ^ i : ℕ) : ℤ) * Y 1 : ℤ) : ZMod R)) (L ^ i)) q‖ - 1) 2
      (torusLaw β R R n) ≤ ENNReal.ofReal C := by
  subst hR
  have hmarg := ((LocHistoryMarginals.proof n hn g Ag b β i
    (rectChain (towerSide L t i) (towerSide L t i)) hcompat hreg).2 0).2.2.2
  replace hmarg := hmarg.trans (MobMeanProof.locMarginal_zero_rect (n := n) (by omega) g b β)
  have hfit : L ^ i ≤ towerSide L t i 0 :=
    Nat.le_mul_of_pos_right _ (NeZero.pos t)
  let G (q : Config (Site (towerSide L t i 0) (towerSide L t i 0)) n) : ℝ :=
    ‖mobMean Z (square ((((((L ^ i : ℕ) : ℤ) * Y 0 : ℤ)) : ZMod (towerSide L t i 0)),
        (((((L ^ i : ℕ) : ℤ) * Y 1 : ℤ)) : ZMod (towerSide L t i 0))) (L ^ i)) q‖ - 1
  have hG : Measurable G := (MobMeanProof.measurable_mobMean _ _).norm.sub measurable_const
  have hfun : (fun q : (rectChain (towerSide L t i) (towerSide L t i)).LocHistory i n =>
      ‖spinMeanHarmonic 1 0 (L ^ i) (spinAmplitude n 1 (B 0) (B i))
        (rectChain (towerSide L t i) (towerSide L t i)) Y none (q 0)‖ - 1) =
      fun q => G (q 0) := by
    funext q
    refine (congrArg (fun v => ‖v‖ - 1) (MobNested.harmonic_mean_eq (towerSide L t i)
      (towerSide L t i) Y hfit hfit (spinAmplitude n 1 (B 0) (B i)) (q 0))).trans ?_
    rw [hZ, LinearIsometryEquiv.norm_map]
  have hmap := eLpNorm_map_measure (p := 2) (g := G)
    (f := fun q : (rectChain (towerSide L t i) (towerSide L t i)).LocHistory i n => q 0)
    (μ := (rectChain (towerSide L t i) (towerSide L t i)).locHistoryLaw (n := n) g b β i)
    hG.aestronglyMeasurable (measurable_pi_apply _).aemeasurable
  exact (congrArg (fun ν => eLpNorm G 2 ν) hmarg.symm).trans_le
    (hmap.trans_le ((congrArg (fun f => eLpNorm f 2
      ((rectChain (towerSide L t i) (towerSide L t i)).locHistoryLaw (n := n) g b β i))
      hfun.symm).trans_le h))

private theorem noise_le {b b' : ℝ} (hb : 0 < b) (h : b / 4 ≤ b') :
    spinNoise b' ≤ 2 * spinNoise b := by
  have hb' : 0 < b' := by linarith
  have h1 : sqrt b ≤ 2 * sqrt b' := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hb'.le]
    linarith
  have h2 : 0 < sqrt b := sqrt_pos.mpr hb
  rw [spinNoise, spinNoise, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (sqrt_pos.mpr hb') h2]
  linarith

/-- The level-`i` normalized block mean has length one up to `O(1/b)` in `L²`. -/
theorem mean_length (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L → ∀ C₁ : ℝ, 0 ≤ C₁ →
    ∃ H₀ B₀ E C : ℝ, 1 ≤ H₀ ∧ 0 < B₀ ∧ 0 ≤ E ∧ 0 < C ∧
    ∀ (β H b : ℝ) (i depth m : ℕ), H₀ ≤ H → H ≤ β → H ≤ b → 1 ≤ m →
      ((i + depth : ℕ) : ℝ) * log L ≤ logLength n β - logLength n H →
      |logLength n b - logLength n β + i * log L| ≤ C₁ →
      B₀ * log (2 + b) ≤ depth →
      ∃ B : ℝ, 0 < B ∧ |b - B| ≤ E ∧
      ∀ (R : ℕ) [NeZero R], R = L ^ i * (m * L ^ depth) → ∀ Y : Lattice,
        eLpNorm (fun q => ‖mobMean (mobAmplitude n β B)
            (square (t := R) (w := R)
              (((((L ^ i : ℕ) : ℤ) * Y 0 : ℤ) : ZMod R),
                ((((L ^ i : ℕ) : ℤ) * Y 1 : ℤ) : ZMod R)) (L ^ i)) q‖ - 1) 2
          (torusLaw β R R n) ≤ ENNReal.ofReal (C * spinNoise b ^ 2) := by
  obtain ⟨Ag, F, c₀, c, Cst, Ls, -, -, -, -, setup⟩ := RegularSetupExists.proof n hn φ hφ
  obtain ⟨Lm, -, spin⟩ := SpinMeanCloseness.proof n hn φ hφ F
  refine ⟨max 4 (max Ls Lm), le_max_left _ _, fun L _ hL hdy C₁ hC₁ => ?_⟩
  have hL4 : 4 ≤ L := (le_max_left _ _).trans hL
  have hLs : Ls ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLm : Lm ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hlogL : 0 < log (L : ℝ) := log_pos (by exact_mod_cast (show 1 < L by omega))
  obtain ⟨K, A, σ, κ, Cf, O, ε, hA, rules, P₀, -, setup⟩ := setup L hLs hdy
  obtain ⟨D₀, -, setup⟩ := setup P₀ le_rfl
  obtain ⟨Hp, M₀, hHp, hM₀, setup⟩ := setup D₀ le_rfl
  obtain ⟨C', Pm, hC', -, spin⟩ := spin L hLm hdy K σ A P₀ D₀ Hp M₀ (by linarith only [hA]) 1 2
    le_rfl one_le_two
  let Pper := max Pm 1
  have hPper : 1 ≤ Pper := le_max_right _ _
  obtain ⟨b₀, -, spin⟩ := spin Pper (le_max_left _ _)
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let E := ((n : ℝ) - 2) * C₁ / 5
  have hE : 0 ≤ E := div_nonneg (mul_nonneg hn2 hC₁) (by norm_num)
  let c₁ := ((n : ℝ) - 2) * C₁ / (2 * π)
  let c₂ := ((n : ℝ) - 2) * log L / (2 * π)
  let H₀ := max Hp (max ((((n : ℝ) - 2) * C₁ + 2 * π) / 5 + 1)
    (max (2 * E + 2 * M₀) (max (b₀ + E) (max (32 * A) (max (Hp + c₁) c₂)))))
  refine ⟨H₀, (2 * Pper + 2) / log L, E, 4 * C',
    (show (1 : ℝ) ≤ Hp by linarith only [hHp]).trans (le_max_left _ _),
    div_pos (by linarith only [hPper]) hlogL, hE, mul_pos (by norm_num) hC', ?_⟩
  intro β H b i depth m hH hHβ hHb hm hlen hclock hroom
  have h0b : H₀ ≤ b := hH.trans hHb
  have hHpH : Hp ≤ H := (le_max_left _ _).trans hH
  simp only [H₀, max_le_iff] at h0b
  obtain ⟨hHpb, hbig, hbE, hbb₀, hbA, hbc₁, hbc₂⟩ := h0b
  have hHp1 : (1 : ℝ) ≤ Hp := by linarith only [hHp]
  have hb1 : 1 ≤ b := hHp1.trans hHpb
  have hΦ : logLength n Hp ≤ logLength n H := logLength_le hn hHp1 hHpH
  let N := gridTop n L Hp β
  have hN : (N : ℝ) * log L ≤ logLength n β - logLength n Hp := by
    have h0 : 0 ≤ (logLength n β - logLength n Hp) / log L :=
      div_nonneg (sub_nonneg.mpr (logLength_le hn hHp1 (hHpH.trans hHβ))) hlogL.le
    exact (le_div_iff₀ hlogL).mp (Nat.floor_le h0)
  have hdN : i + depth ≤ N := by
    refine Nat.le_floor ((le_div_iff₀ hlogL).mpr ?_)
    linarith only [hlen, hΦ]
  have hiN : i ≤ N := (Nat.le_add_right _ _).trans hdN
  obtain ⟨bs, Bs, Ys, hset⟩ := setup Hp le_rfl β (hHpH.trans hHβ)
  obtain ⟨-, hrem, hclose⟩ := hset.strength i hiN
  have hΦB : logLength n (Bs i) = logLength n β - i * log L := by
    rw [hrem.2.2.2, log_pow]
  have hbB : |b - Bs i| ≤ E := by
    refine strength_close hn hb1 hrem.2.2.1 (by linarith only [hbig]) ?_
    rw [hΦB, sub_sub_eq_add_sub, add_sub_right_comm]
    exact hclock
  have hbB' := abs_le.mp hbB
  have hB0 : 0 < Bs i := by linarith only [hbB'.2, hbE, hM₀, hE, hb1]
  refine ⟨Bs i, hB0, hbB, fun R _ hR Y => ?_⟩
  let t := m * L ^ depth
  have ht0 : 0 < t := Nat.mul_pos hm (pow_pos (by omega) _)
  let _ : NeZero t := ⟨ht0.ne'⟩
  obtain ⟨hadm, hmargin⟩ := window (β := β) (Hp := Hp) (P := P₀) (D := D₀) (A := A)
    (Pper := Pper) (b := b) (B := Bs i) (C₁ := C₁) (N := N) hn hL4 hm φ hHp1
    (by linarith only [hA]) hPper hb1 hbA hB0.le
    (by linarith only [hbB'.1, hbE, hM₀, hE]) hdN hN hclock hbc₁ hbc₂ hroom t rfl
  rw [← hset.grid] at hadm
  have hb₀B : b₀ ≤ Bs i := by linarith only [hbB'.2, hbb₀]
  have hspin := spin N β bs Bs Ys κ Cf (SpinMeanSetup.ofRegular hset) 0 i
    (by simpa only [Nat.zero_add] using hiN) (by simpa only [Nat.zero_add] using hb₀B) t t
  let P (l : ℕ) : Prop :=
    (rectChain (towerSide L t l) (towerSide L t l)).IsAdmitted K.grid
      (⟨L, Hp, P₀, D₀, N⟩ : StepScales n) A l →
    LocMargin L N l (towerSide L t l 0) (towerSide L t l 0) (Bs l) Pper →
    SpinLpLe ((rectChain (towerSide L t l) (towerSide L t l)).locHistoryLaw (n := n)
        K.grid bs β l) 2
      (fun q => ‖spinMeanHarmonic 1 0 (L ^ i) (spinAmplitude n 1 (Bs 0) (Bs l))
        (rectChain (towerSide L t l) (towerSide L t l)) Y none (q 0)‖ - 1)
      (C' * spinNoise (bs l) ^ 2)
  have h' : P (0 + i) := fun a a' => (hspin a a').2 Y none
  have h'' : P i := by rwa [Nat.zero_add] at h'
  have hmean := (h'' hadm hmargin).2
  have hpos : ∀ k ≤ N, 1 ≤ bs k := fun k hk =>
    Tools.one_le_strength (s := (⟨L, Hp, P₀, D₀, N⟩ : StepScales n))
      (Tools.stiffGamma_nonneg hn (show 1 ≤ L by omega)) hHp (hset.strength k hk).1
  have hZ : spinAmplitude n 1 (Bs 0) (Bs i) = mobAmplitude n β (Bs i) := by
    rw [MobTelescope.remaining_zero hn (hset.strength 0 (Nat.zero_le _)).2.1]
    rfl
  have hres := transfer (n := n) hn K.grid Ag bs Bs β _ _ Y t hadm.compatible (fun k hk =>
    ⟨by rw [hset.grid]; exact rules.1, zero_lt_one.trans_le (hpos k (hk.le.trans hiN))⟩)
    hZ hmean R hR
  refine hres.trans (ENNReal.ofReal_le_ofReal ?_)
  have hbs : b / 4 ≤ bs i := by
    have h := (abs_le.mp hclose).1
    linarith only [h, hbB'.2, hbE, hb1]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (sqrt_nonneg _))
    (noise_le (by linarith only [hb1]) hbs) 2) hC'.le
  exact h.trans_eq (by ring)

end SigmaModel.CalMeanNorm
