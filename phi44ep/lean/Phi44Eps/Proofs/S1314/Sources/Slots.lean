module

public import Phi44Eps.Statements.S9.Forms
public import Phi44Eps.Proofs.S9.LinearEquation.SoftProbe
import Phi44Eps.Proofs.S9.Derivatives.Probe
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cumulants with one direction that decays around a point

Paper `paper/phi44eps.tex`, lines 5186–5190. The values of the derivatives of `log Z_r` at unit probes are bounded with powers of the distances (`UnitBounds`, from Propositions 9.3 and 9.4). One direction is replaced by a function that decays exponentially around a point `y`
(`exists_slot`), and then two directions (`exists_two_slots`). Lengths are in units of `M`; `p` is a point of reference, and `D` bounds the distances of the other directions from `p`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.SourceFlow

open LinearEq

/-! ### Functions that vary slowly -/

/-- `L` changes at most by the factor `(1+|b-c|)^n`. -/
@[expose] def SlowFn (n : ℕ) (L : Space → ℝ) : Prop := ∀ b c, L b ≤ (1 + ‖b - c‖) ^ n * L c

theorem SlowFn.mul {n n' : ℕ} {L L' : Space → ℝ} (h : SlowFn n L) (h' : SlowFn n' L') (h0 : ∀ b, 0 ≤ L b) (h0' : ∀ b, 0 ≤ L' b) : SlowFn (n + n') fun b => L b * L' b := fun b c => by
  refine (mul_le_mul (h b c) (h' b c) (h0' b) (mul_nonneg (by positivity) (h0 c))).trans_eq ?_
  ring

theorem SlowFn.const_mul {n : ℕ} {L : Space → ℝ} (h : SlowFn n L) {a : ℝ} (ha : 0 ≤ a) : SlowFn n fun b => a * L b := fun b c => (mul_le_mul_of_nonneg_left (h b c) ha).trans_eq (by ring)

theorem slowFn_dist (p : Space) : SlowFn 1 fun b => 1 + ‖b - p‖ := fun b c => by
  have h := norm_sub_le_norm_sub_add_norm_sub b c p
  have h1 := norm_nonneg (b - c)
  have h2 := norm_nonneg (c - p)
  nlinarith

theorem SlowFn.pow {n : ℕ} {L : Space → ℝ} (h : SlowFn n L) (h0 : ∀ b, 0 ≤ L b) (m : ℕ) : SlowFn (n * m) fun b => L b ^ m := fun b c => (pow_le_pow_left₀ (h0 b) (h b c) m).trans_eq (by ring)

theorem slowFn_inv (p : Space) (m : ℕ) : SlowFn m fun b => ((1 + ‖p - b‖) ^ m)⁻¹ := fun b c => by
  have h := slowFn_dist p c b
  dsimp only at h ⊢
  rw [pow_one, norm_sub_rev c b, norm_sub_rev c p, norm_sub_rev b p] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h.trans_eq (mul_comm _ _)) m

variable {s : ℕ}

/-- `∏_i (1+|a_i-y|)^{-m}`. -/
@[expose] noncomputable def spread (m : ℕ) (a : Fin s → Space) (y : Space) : ℝ := ∏ i, ((1 + ‖a i - y‖) ^ m)⁻¹

theorem spread_pos (m : ℕ) (a : Fin s → Space) (y : Space) : 0 < spread m a y := prod_pos fun _ _ => by positivity

theorem slowFn_spread (m : ℕ) (a : Fin s → Space) : SlowFn (s * m) (spread m a) := fun b c => by
  refine (prod_le_prod₀ (fun i _ => by positivity) fun i _ => slowFn_inv (a i) m b c).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm m s, spread]

theorem spread_snoc (m : ℕ) (a : Fin s → Space) (b y : Space) : spread m (Fin.snoc (α := fun _ => Space) a b) y = spread m a y * ((1 + ‖b - y‖) ^ m)⁻¹ := by
  rw [spread, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, spread]

private theorem exists_exp_const (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ n ≤ D * Real.exp (t / 2) := by
  refine ⟨2 ^ n * n.factorial * Real.exp (1 / 2), by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp ((1 + t) / 2) (by positivity) n
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  rw [show (1 + t) / 2 = 1 / 2 + t / 2 by ring, Real.exp_add]
  ring

/-- `exists_soft_probe` for functions that vary slowly. -/
theorem exists_soft (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε M : ℝ}, 1 ≤ M → ∀ {Φ : Field → ℝ}, IsFiniteLinear Φ → ∀ {L : Space → ℝ}, SlowFn n L → (∀ x p, IsUnitProbe ε M (M • x) p → |Φ p| ≤ L x) →
    ∀ (y : Site) {A : Field}, A.support.Finite → (∀ z, |A z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) → |Φ A| ≤ C * L (scaledSite M y) := by
  obtain ⟨D, hD, h1⟩ := exists_exp_const n
  obtain ⟨C, hC, h2⟩ := exists_soft_probe hD
  refine ⟨C, hC, fun {ε M} hM {Φ} hΦ {L} hs hL y {A} hf hA => ?_⟩
  have hM0 : 0 < M := by linarith
  have hL0 (x : Space) : 0 ≤ L x := (abs_nonneg _).trans (hL x 0 ⟨fun z => by simpa using (Real.rpow_pos_of_pos hM0 _).le, fun _ _ => rfl⟩)
  refine h2 hM hΦ hL (fun x y => (hs x y).trans (mul_le_mul_of_nonneg_right (h1 _ (norm_nonneg _)) (hL0 y))) (scaledSite M y) hf fun z => (hA z).trans_eq ?_
  have h3 : scaledSite M z - scaledSite M y = scaledSite M (z - y) := by
    ext i
    simp [scaledSite, siteToSpace]
    ring
  rw [h3, siteDecay, siteNorm, scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hM0.le, div_eq_inv_mul ‖siteToSpace (z - y)‖ M]

/-! ### The bounds at unit probes -/

/-- The bounds of Propositions 9.3 and 9.4 for `log Z` at one length and one source, with powers of the diameter. `γ` is the coupling. -/
structure UnitBounds (K γ : ℝ) (W : SourceJet) (ε M : ℝ) (h : Field) : Prop where
  nonneg : 0 ≤ K
  coupling : 0 ≤ γ
  first : ∀ (a : Space) (u : Field), IsUnitProbe ε M (M • a) u → ∀ q : Fin 1 → Field, q 0 = u → |W 1 h q| ≤ K * (1 + sourceAmplitude ε M (M • a) h)
  second : ∀ (a : Fin 2 → Space) (q : Fin 2 → Field), (∀ i, IsUnitProbe ε M (M • a i) (q i)) → |W 2 h q| ≤ K * ((1 + configDiam a) ^ 8000)⁻¹
  small : ∀ k, 2 ≤ k → k ≤ 5 → ∀ (a : Fin (k + 1) → Space) (q : Fin (k + 1) → Field), (∀ i, IsUnitProbe ε M (M • a i) (q i)) →
    |W (k + 1) h q| ≤ K * γ * (1 + sourceAmplitude ε M (M • a 0) h) ^ 40 * ((1 + configDiam a) ^ 8000)⁻¹

/-- The power of the amplitude with `s` other directions. -/
@[expose] def ampPower (s : ℕ) : ℕ := if s = 0 then 1 else if s = 1 then 0 else 40

/-- The power of the coupling with `s` other directions. -/
@[expose] noncomputable def slotCoupling (γ : ℝ) (s : ℕ) : ℝ := if 2 ≤ s then γ else 1

theorem slotCoupling_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (s : ℕ) : 0 ≤ slotCoupling γ s := by
  unfold slotCoupling
  split_ifs
  exacts [hγ, zero_le_one]

theorem one_add_amplitude_le {ε M : ℝ} (hM : 0 < M) {h : Field} (hh : IsSource h) (a b : Space) : 1 + sourceAmplitude ε M (M • a) h ≤ (1 + ‖a - b‖) * (1 + sourceAmplitude ε M (M • b) h) := by
  have h1 := one_add_amplitudeFrom_le (ε := ε) (R := M) (h := h) (ρ := fun z => ‖siteToSpace z - M • a‖) (ρ' := fun z => ‖siteToSpace z - M • b‖) (d := M * ‖a - b‖) hM (by positivity) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun z => by
      have h2 := norm_sub_le_norm_sub_add_norm_sub (siteToSpace z) (M • a) (M • b)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hM.le] at h2
      linarith) (hh.bddAbove ε hM _)
  rwa [mul_div_cancel_left₀ _ hM.ne'] at h1

private theorem inv_diam_le_spread (hs : s ≤ 5) (a : Fin s → Space) (b : Space) : ((1 + configDiam (Fin.snoc (α := fun _ => Space) a b)) ^ 8000)⁻¹ ≤ spread 1000 a b := by
  have hd := Derivatives.configDiam_nonneg (Fin.snoc (α := fun _ => Space) a b : Fin (s + 1) → Space)
  have h1 (i : Fin s) : (1 + ‖a i - b‖) ^ 1000 ≤ (1 + configDiam (Fin.snoc (α := fun _ => Space) a b)) ^ 1000 := by
    have h2 := Derivatives.norm_sub_le_configDiam (Fin.snoc (α := fun _ => Space) a b : Fin (s + 1) → Space) i.castSucc (Fin.last s)
    rw [Fin.snoc_castSucc, Fin.snoc_last] at h2
    exact pow_le_pow_left₀ (by positivity) (by linarith only [h2]) _
  rw [spread, prod_inv_distrib]
  refine inv_anti₀ (prod_pos fun _ _ => by positivity) ((prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h1 i).trans ?_)
  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [hd]) (by omega)

variable {K γ ε M : ℝ} {W : SourceJet} {h : Field}

/-- The value with one more unit probe, as a function of its position. -/
private theorem slot_probe (H : UnitBounds K γ W ε M h) (hM : 0 < M) (hh : IsSource h) (hs : s ≤ 5) {a : Fin s → Space} {v : Fin s → Field} (hv : ∀ i, IsUnitProbe ε M (M • a i) (v i)) {p : Space} {D : ℝ} (hD : 0 ≤ D) (ha : ∀ i, ‖a i - p‖ ≤ D)
    {b : Space} {u : Field} (hu : IsUnitProbe ε M (M • b) u) :
    |W (s + 1) h (Fin.snoc (α := fun _ => Field) v u)| ≤ K * slotCoupling γ s * (1 + sourceAmplitude ε M (M • p) h) ^ ampPower s * (1 + D) ^ 40 * ((1 + ‖b - p‖) * spread 1000 a b) := by
  have hK := H.nonneg
  have hγ := H.coupling
  have hA (x : Space) : 0 ≤ sourceAmplitude ε M x h := amplitudeFrom_nonneg hM fun _ => norm_nonneg _
  have hsp := spread_pos 1000 a b
  have hD1 : 1 ≤ (1 + D) ^ 40 := one_le_pow₀ (by linarith only [hD])
  have hq (i : Fin (s + 1)) : IsUnitProbe ε M (M • (Fin.snoc (α := fun _ => Space) a b : Fin (s + 1) → Space) i) ((Fin.snoc (α := fun _ => Field) v u : Fin (s + 1) → Field) i) := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last, Fin.snoc_last]
      exact hu
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hv i
  have hdiam := inv_diam_le_spread hs a b
  rcases s with _ | _ | s
  · have h1 := H.first b u hu (Fin.snoc (α := fun _ => Field) v u) (Fin.snoc_last (α := fun _ : Fin (0 + 1) => Field) u v)
    have h2 := one_add_amplitude_le (ε := ε) hM hh b p
    have h3 : spread 1000 a b = 1 := by simp [spread]
    have h4 : 0 ≤ 1 + sourceAmplitude ε M (M • p) h := by linarith only [hA (M • p)]
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans ?_)
    simp only [slotCoupling, ampPower, h3, ite_true, pow_one, mul_one, show ¬2 ≤ 0 by norm_num, ite_false]
    calc K * ((1 + ‖b - p‖) * (1 + sourceAmplitude ε M (M • p) h)) = K * (1 + sourceAmplitude ε M (M • p) h) * 1 * (1 + ‖b - p‖) := by rw [mul_one, mul_assoc, mul_comm (1 + sourceAmplitude ε M (M • p) h)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD1 (by positivity)) (by positivity)
  · refine (H.second _ _ hq).trans ((mul_le_mul_of_nonneg_left hdiam hK).trans ?_)
    simp only [slotCoupling, ampPower, zero_add, one_ne_zero, ite_false, ite_true, show ¬2 ≤ 1 by norm_num, mul_one, pow_zero]
    have h1 : 1 ≤ 1 + ‖b - p‖ := le_add_of_nonneg_right (norm_nonneg _)
    calc K * spread 1000 a b = K * 1 * (1 * spread 1000 a b) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hD1 hK) (mul_le_mul_of_nonneg_right h1 hsp.le) (by positivity) (by positivity)
  · have h1 := H.small (s + 1 + 1) (by omega) hs _ _ hq
    have e0 : (Fin.snoc (α := fun _ => Space) a b : Fin (s + 1 + 1 + 1) → Space) 0 = a 0 := Fin.snoc_castSucc (α := fun _ : Fin (s + 1 + 1 + 1) => Space) b a 0
    rw [e0] at h1
    have h2 : 1 + sourceAmplitude ε M (M • a 0) h ≤ (1 + D) * (1 + sourceAmplitude ε M (M • p) h) :=
      (one_add_amplitude_le hM hh _ p).trans (mul_le_mul_of_nonneg_right (by linarith only [ha 0]) (by linarith only [hA (M • p)]))
    have h3 := pow_le_pow_left₀ (by linarith only [hA (M • a 0)]) h2 40
    have h4 : 1 ≤ 1 + ‖b - p‖ := le_add_of_nonneg_right (norm_nonneg _)
    have h5 : 0 ≤ 1 + sourceAmplitude ε M (M • p) h := by linarith only [hA (M • p)]
    have e1 : slotCoupling γ (s + 1 + 1) = γ := ite_eq_left (by omega)
    have e2 : ampPower (s + 1 + 1) = 40 := by simp [ampPower]
    rw [e1, e2]
    calc _ ≤ K * γ * ((1 + D) * (1 + sourceAmplitude ε M (M • p) h)) ^ 40 * (1 * spread 1000 a b) := by
          rw [one_mul]
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) hdiam (by positivity) (by positivity))
      _ ≤ K * γ * ((1 + D) * (1 + sourceAmplitude ε M (M • p) h)) ^ 40 * ((1 + ‖b - p‖) * spread 1000 a b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hsp.le) (by positivity)
      _ = _ := by
        rw [mul_pow]
        generalize (1 + D) ^ 40 = x
        generalize (1 + sourceAmplitude ε M (M • p) h) ^ 40 = z
        ring

private theorem linear_last (hW : ∀ q : Fin (s + 1) → Field, (∀ i, (q i).support.Finite) → ∀ (i : Fin (s + 1)) (u v : Field) (a b : ℝ), u.support.Finite → v.support.Finite →
    W (s + 1) h (Function.update q i (a • u + b • v)) = a * W (s + 1) h (Function.update q i u) + b * W (s + 1) h (Function.update q i v)) {v : Fin s → Field} (hv : ∀ i, (v i).support.Finite) :
    IsFiniteLinear fun u => W (s + 1) h (Fin.snoc (α := fun _ => Field) v u) := fun u u' a b hu hu' => by
  have e (w : Field) : (Fin.snoc (α := fun _ => Field) v w : Fin (s + 1) → Field) = Function.update (Fin.snoc (α := fun _ => Field) v 0) (Fin.last s) w := (Fin.update_snoc_last (α := fun _ : Fin (s + 1) => Field) 0 v w).symm
  dsimp only
  rw [e, e u, e u']
  refine hW _ (fun i => ?_) _ _ _ _ _ hu hu'
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]
    simp
  · rw [Fin.snoc_castSucc]
    exact hv i

/-- **One direction that decays around the site `y`.** -/
theorem exists_slot (s : ℕ) (hs : s ≤ 5) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {K γ ε M : ℝ} {W : SourceJet} {h : Field}, UnitBounds K γ W ε M h → IsSourceJet W → 1 ≤ M → IsSource h → ∀ {a : Fin s → Space} {v : Fin s → Field}, (∀ i, IsUnitProbe ε M (M • a i) (v i)) →
    ∀ {p : Space} {D : ℝ}, 0 ≤ D → (∀ i, ‖a i - p‖ ≤ D) → ∀ (y : Site) {A : Field}, A.support.Finite → (∀ z, |A z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) →
    |W (s + 1) h (Fin.snoc (α := fun _ => Field) v A)| ≤
      C * (K * slotCoupling γ s * (1 + sourceAmplitude ε M (M • p) h) ^ ampPower s * (1 + D) ^ 40 * ((1 + ‖scaledSite M y - p‖) * spread 1000 a (scaledSite M y))) := by
  obtain ⟨C, hC, h1⟩ := exists_soft (1 + s * 1000)
  refine ⟨C, hC, fun {K γ ε M W h} H hW hM hh {a v} hv {p D} hD ha y {A} hf hA => ?_⟩
  have hM0 : 0 < M := by linarith
  have hA0 : 0 ≤ sourceAmplitude ε M (M • p) h := amplitudeFrom_nonneg hM0 fun _ => norm_nonneg _
  have h0 := mul_nonneg H.nonneg (slotCoupling_nonneg H.coupling s)
  exact h1 hM (linear_last (hW.linear (s + 1) (Nat.le_add_left 1 s) h hh) fun i => Derivatives.probe_finite (hv i))
    (L := fun b => K * slotCoupling γ s * (1 + sourceAmplitude ε M (M • p) h) ^ ampPower s * (1 + D) ^ 40 * ((1 + ‖b - p‖) * spread 1000 a b))
    (((slowFn_dist p).mul (slowFn_spread 1000 a) (fun _ => by positivity) fun _ => (spread_pos _ _ _).le).const_mul (by positivity)) (fun b u hu => slot_probe H hM0 hh hs hv hD ha hu) y hf hA

end Phi44Eps.Proofs.SourceFlow
