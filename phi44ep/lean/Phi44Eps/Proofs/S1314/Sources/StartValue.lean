module

public import Phi44Eps.Proofs.S1314.Sources.StartTerms
import Phi44Eps.Proofs.S1314.Sources.FlowPairing
import Phi44Eps.Proofs.S9.Derivatives.Probe
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Phi44Eps.Proofs.S9.Transfer.Identities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The value of `½ tr(Q ∂²W) + ½ ⟨∂W, Q ∂W⟩` at unit probes

Paper `paper/phi44eps.tex`, lines 5183–5190. `exists_start_value` bounds a derivative of order `k+1 ≤ 4` at unit probes around the points `M a_i` by `(1+[h]_{a_0})^{40(k+1)} (1+diam a)^{-400-4k}`, with a factor `γ` (the coupling)
if the order is at least three: then every term contains a derivative of `log Z` of order at least three.
-/

public section

open Finset

namespace Phi44Eps.Proofs.SourceFlow

open LinearEq

variable {k : ℕ}

/-- The pairing with `Q_M` of a bilinear functional whose value at two functions around `y` decays in the distance from `y/M` to the points `a_i`. -/
private theorem exists_pair_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε M : ℝ}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → 1 ≤ M → ∀ {k : ℕ} (a : Fin (k + 1) → Space) {c : ℝ}, 0 ≤ c → ∀ {Ψ : Field → Field → ℝ}, IsFiniteBilinear Ψ →
    (∀ (y : Site) (A B : Field), A.support.Finite → B.support.Finite → (∀ z, |A z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) → (∀ z, |B z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) →
      |Ψ A B| ≤ c * ((1 + ‖scaledSite M y - a 0‖) ^ 41 * spread 1000 a (scaledSite M y))) →
    Summable (fun p : Site × Site => flowKernel ε M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1)) →
    |∑' p : Site × Site, flowKernel ε M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1)| ≤ C * c * ((1 + configDiam a) ^ 500)⁻¹ := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_flow_pairing
  obtain ⟨C₂, hC₂, h2⟩ := exists_spread_sum
  refine ⟨C₁ * C₂, by positivity, fun {ε M} hε hM {k} a {c} hc {Ψ} hΨ hP hs => ?_⟩
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le hM).ne'
  refine (h1 hε hM hΨ (Q := c * (C₂ * M ^ 3 * ((1 + configDiam a) ^ 500)⁻¹)) hP (fun F => ?_) hs).trans_eq ?_
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h2 M hM a F) hc
  · generalize ((1 + configDiam a) ^ 500)⁻¹ = x
    field_simp

private theorem prod_sub {n : ℕ} (I : Finset (Fin n)) (f : Fin n → ℝ) : ∏ j, f (I.orderEmbOfFin rfl j) = ∏ i ∈ I, f i := by
  rw [← prod_coe_sort I f]
  exact Fintype.prod_equiv (I.orderIsoOfFin rfl).toEquiv _ _ fun j => rfl

private theorem spread_split {n : ℕ} (I : Finset (Fin n)) (a : Fin n → Space) (y : Space) :
    spread 1000 (fun j => a (I.orderEmbOfFin rfl j)) y * spread 1000 (fun j => a (Iᶜ.orderEmbOfFin rfl j)) y = spread 1000 a y := by
  have h1 := prod_sub I fun i => ((1 + ‖a i - y‖) ^ 1000)⁻¹
  have h2 := prod_sub Iᶜ fun i => ((1 + ‖a i - y‖) ^ 1000)⁻¹
  rw [spread, spread, spread, h1, h2, prod_mul_prod_compl]

private theorem coupling_split {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {s t : ℕ} (hst : s + t = k + 1) : slotCoupling γ s * slotCoupling γ t ≤ slotCoupling γ k := by
  unfold slotCoupling
  split_ifs
  all_goals first | omega | nlinarith

private theorem ampPower_split {s t : ℕ} (hst : s + t = k + 1) : ampPower s + ampPower t ≤ 40 * (k + 1) := by
  unfold ampPower
  split_ifs <;> omega

/-- The terms of the drift. -/
private theorem exists_drift_point : ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k ≤ 3 → ∀ {K γ ε M : ℝ} {W : SourceJet} {h : Field}, UnitBounds K γ W ε M h → γ ≤ 1 → IsSourceJet W → 1 ≤ M → IsSource h → ∀ {a : Fin (k + 1) → Space} {v : Fin (k + 1) → Field},
    (∀ i, IsUnitProbe ε M (M • a i) (v i)) → ∀ (I : Finset (Fin (k + 1))) (y : Site) (A B : Field), A.support.Finite → B.support.Finite → (∀ z, |A z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) →
    (∀ z, |B z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) →
    |W (I.card + 1) h (subfamilySnoc v I A) * W (Iᶜ.card + 1) h (subfamilySnoc v Iᶜ B)| ≤
      C * (K ^ 2 * slotCoupling γ k * (1 + sourceAmplitude ε M (M • a 0) h) ^ (40 * (k + 1)) * (1 + configDiam a) ^ 80) * ((1 + ‖scaledSite M y - a 0‖) ^ 41 * spread 1000 a (scaledSite M y)) := by
  choose! C hC h1 using fun s (hs : s ≤ 5) => exists_slot s hs
  have hS (s : ℕ) (hs : s ≤ 5) : C s ≤ ∑ t ∈ range 6, |C t| := (le_abs_self _).trans (single_le_sum (f := fun t => |C t|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega)))
  set S := ∑ t ∈ range 6, |C t|
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨S ^ 2, by positivity, fun {k} hk {K γ ε M W h} H hγ1 hW hM hh {a v} hv I y A B hAf hBf hA hB => ?_⟩
  have hM0 : 0 < M := by linarith
  have hA0 : 0 ≤ sourceAmplitude ε M (M • a 0) h := amplitudeFrom_nonneg hM0 fun _ => norm_nonneg _
  have hD := Derivatives.configDiam_nonneg a
  have hcard : I.card + Iᶜ.card = k + 1 := by rw [card_add_card_compl, Fintype.card_fin]
  have hK := H.nonneg
  have h2 (J : Finset (Fin (k + 1))) (hJ : J.card ≤ 5) {B : Field} (hBf : B.support.Finite) (hB : ∀ z, |B z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) :=
    (h1 J.card hJ H hW hM hh (a := fun j => a (J.orderEmbOfFin rfl j)) (v := fun j => v (J.orderEmbOfFin rfl j)) (fun i => hv _) (p := a 0) hD (fun i => Derivatives.norm_sub_le_configDiam a _ 0) y hBf hB)
  have hs1 (J : Finset (Fin (k + 1))) := (spread_pos 1000 (fun j => a (J.orderEmbOfFin rfl j)) (scaledSite M y)).le
  have hsc (s : ℕ) := slotCoupling_nonneg H.coupling s
  have h3 (J : Finset (Fin (k + 1))) (hJ : J.card ≤ 5) {B : Field} (hBf : B.support.Finite) (hB : ∀ z, |B z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) :=
    (h2 J hJ hBf hB).trans (mul_le_mul_of_nonneg_right (hS _ hJ) (by have := hs1 J; have := hsc J.card; positivity))
  rw [abs_mul]
  refine (mul_le_mul (h3 I (by omega) hAf hA) (h3 Iᶜ (by omega) hBf hB) (abs_nonneg _) (by have := hs1 I; have := hsc I.card; positivity)).trans ?_
  have hx : 1 ≤ 1 + sourceAmplitude ε M (M • a 0) h := le_add_of_nonneg_right hA0
  have hu : 1 ≤ 1 + ‖scaledSite M y - a 0‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h4 := coupling_split (k := k) H.coupling hγ1 hcard
  have h5 := pow_le_pow_right₀ hx (ampPower_split (k := k) hcard)
  have h6 := pow_le_pow_right₀ hu (show 2 ≤ 41 by norm_num)
  have h7 := spread_split I a (scaledSite M y)
  have hs := (spread_pos 1000 a (scaledSite M y)).le
  have hx0 := zero_le_one.trans hx
  have hu0 := zero_le_one.trans hu
  have hE : 0 ≤ 1 + configDiam a := by linarith
  rw [← h7] at hs ⊢
  rw [pow_add] at h5
  rw [show (80 : ℕ) = 40 + 40 from rfl, pow_add (1 + configDiam a)]
  have a1 := hsc I.card
  have a2 := hsc Iᶜ.card
  have a3 := hsc k
  generalize slotCoupling γ k = g at *
  generalize slotCoupling γ I.card = g₁ at *
  generalize slotCoupling γ Iᶜ.card = g₂ at *
  generalize spread 1000 (fun j => a (I.orderEmbOfFin rfl j)) (scaledSite M y) = s₁ at *
  generalize spread 1000 (fun j => a (Iᶜ.orderEmbOfFin rfl j)) (scaledSite M y) = s₂ at *
  have b1 : 0 ≤ (1 + sourceAmplitude ε M (M • a 0) h) ^ ampPower I.card := pow_nonneg hx0 _
  have b2 : 0 ≤ (1 + sourceAmplitude ε M (M • a 0) h) ^ ampPower Iᶜ.card := pow_nonneg hx0 _
  have b4 : 0 ≤ (1 + configDiam a) ^ 40 := pow_nonneg hE _
  clear h1 h2 h3 hv
  generalize (1 + sourceAmplitude ε M (M • a 0) h) ^ ampPower I.card = p₁ at *
  generalize (1 + sourceAmplitude ε M (M • a 0) h) ^ ampPower Iᶜ.card = p₂ at *
  generalize (1 + sourceAmplitude ε M (M • a 0) h) ^ (40 * (k + 1)) = p at *
  generalize (1 + configDiam a) ^ 40 = e at *
  generalize 1 + ‖scaledSite M y - a 0‖ = u at *
  have b5 : 0 ≤ u ^ 41 := pow_nonneg hu0 _
  generalize u ^ 41 = w at *
  calc _ = S ^ 2 * K ^ 2 * (e * e) * (g₁ * g₂) * (p₁ * p₂) * u ^ 2 * (s₁ * s₂) := by ring
    _ ≤ S ^ 2 * K ^ 2 * (e * e) * g * p * w * (s₁ * s₂) := by
        have c1 := mul_nonneg a1 a2
        have c2 := mul_nonneg b1 b2
        have c3 := c2.trans h5
        gcongr
    _ = _ := by ring

/-- **The bound at unit probes** (lines 5183–5190). -/
theorem exists_start_value : ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k ≤ 3 → ∀ {K γ ε M : ℝ} {W : SourceJet} {h : Field}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → UnitBounds K γ W ε M h → γ ≤ 1 → IsSourceJet W → 1 ≤ M → IsSource h →
    ∀ {a : Fin (k + 1) → Space} {v : Fin (k + 1) → Field}, (∀ i, IsUnitProbe ε M (M • a i) (v i)) →
    Summable (fun p : Site × Site => flowKernel ε M (p.1 - p.2) * W (k + 1 + 1 + 1) h (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) v (Pi.single p.1 1)) (Pi.single p.2 1))) →
    (∀ I, Summable fun p : Site × Site => flowKernel ε M (p.1 - p.2) * W (I.card + 1) h (subfamilySnoc v I (Pi.single p.1 1)) * W (Iᶜ.card + 1) h (subfamilySnoc v Iᶜ (Pi.single p.2 1))) →
    |jetTrace (flowKernel ε M) W (k + 1) h v / 2 + jetDrift (flowKernel ε M) W W (k + 1) h v / 2| ≤
      C * (K + K ^ 2) * slotCoupling γ k * ((1 + sourceAmplitude ε M (M • a 0) h) ^ (40 * (k + 1)) / (1 + configDiam a) ^ (400 + 4 * k)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_pair_bound
  choose! C hC h2 using fun s (hs : 1 ≤ s ∧ s ≤ 4) => exists_two_slots s hs.1 hs.2
  obtain ⟨C₃, hC₃, h3⟩ := exists_drift_point
  have hS (s : ℕ) (hs : 1 ≤ s ∧ s ≤ 4) : C s ≤ ∑ t ∈ range 5, |C t| := (le_abs_self _).trans (single_le_sum (f := fun t => |C t|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega)))
  set S := ∑ t ∈ range 5, |C t|
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C₁ * S + 16 * (C₁ * C₃), by positivity, fun {k} hk {K γ ε M W h} hε H hγ1 hW hM hh {a v} hv hs1 hs2 => ?_⟩
  have hM0 : 0 < M := by linarith
  have hA0 : 0 ≤ sourceAmplitude ε M (M • a 0) h := amplitudeFrom_nonneg hM0 fun _ => norm_nonneg _
  have hD := Derivatives.configDiam_nonneg a
  have hK := H.nonneg
  have hγ := H.coupling
  have hsc := slotCoupling_nonneg H.coupling k
  have hvf (i : Fin (k + 1)) := Derivatives.probe_finite (hv i)
  have hsp (y : Site) := (spread_pos 1000 a (scaledSite M y)).le
  have hx : 1 ≤ 1 + sourceAmplitude ε M (M • a 0) h := le_add_of_nonneg_right hA0
  have hE : 1 ≤ 1 + configDiam a := le_add_of_nonneg_right hD
  have hγk : γ ≤ slotCoupling γ k := by
    unfold slotCoupling
    split_ifs
    exacts [le_rfl, hγ1]
  -- the trace
  have t1 := h1 hε hM a (c := S * (K * slotCoupling γ k * (1 + sourceAmplitude ε M (M • a 0) h) ^ (40 * (k + 1)) * (1 + configDiam a) ^ 80)) (by positivity)
    (Ψ := fun A B => W (k + 1 + 1 + 1) h (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) v A) B))
    ⟨fun u hu => linear_second_last hW hh hvf hu, fun u hu => linear_snoc hW hh (Transfer.finite_snoc hvf hu)⟩ (fun y A B hAf hBf hA hB => by
      refine (h2 (k + 1) ⟨by omega, by omega⟩ H hW hM hh hv hD (fun i => Derivatives.norm_sub_le_configDiam a i 0) y hAf hBf hA hB).trans ?_
      have c1 := pow_le_pow_right₀ hx (show 40 ≤ 40 * (k + 1) by omega)
      have c2 := pow_le_pow_right₀ hE (show 40 ≤ 80 by norm_num)
      have c3 := hS (k + 1) ⟨by omega, by omega⟩
      have c4 := hsp y
      rw [← mul_assoc]
      gcongr) hs1
  -- the drift
  have t2 (I : Finset (Fin (k + 1))) := h1 hε hM a (c := C₃ * (K ^ 2 * slotCoupling γ k * (1 + sourceAmplitude ε M (M • a 0) h) ^ (40 * (k + 1)) * (1 + configDiam a) ^ 80)) (by positivity)
    (Ψ := fun A B => W (I.card + 1) h (subfamilySnoc v I A) * W (Iᶜ.card + 1) h (subfamilySnoc v Iᶜ B))
    ⟨fun u hu a' b' c' d' ha' hb' => by
        have := linear_snoc hW hh (v := fun j => v (I.orderEmbOfFin rfl j)) (fun _ => hvf _) a' b' c' d' ha' hb'
        simp only [subfamilySnoc] at this ⊢
        rw [this]
        ring,
      fun u hu a' b' c' d' ha' hb' => by
        have := linear_snoc hW hh (v := fun j => v (Iᶜ.orderEmbOfFin rfl j)) (fun _ => hvf _) a' b' c' d' ha' hb'
        simp only [subfamilySnoc] at this ⊢
        rw [this]
        ring⟩ (h3 hk H hγ1 hW hM hh hv I) (by simpa only [mul_assoc] using hs2 I)
  have t3 : (1 + configDiam a) ^ 80 * ((1 + configDiam a) ^ 500)⁻¹ ≤ ((1 + configDiam a) ^ (400 + 4 * k))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ hE (by omega)
  have t4 : |jetDrift (flowKernel ε M) W W (k + 1) h v| ≤ 16 * (C₁ * (C₃ * (K ^ 2 * slotCoupling γ k * (1 + sourceAmplitude ε M (M • a 0) h) ^ (40 * (k + 1)) * (1 + configDiam a) ^ 80)) * ((1 + configDiam a) ^ 500)⁻¹) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun I _ => ?_).trans (b := ∑ _I : Finset (Fin (k + 1)), C₁ * (C₃ * (K ^ 2 * slotCoupling γ k * (1 + sourceAmplitude ε M (M • a 0) h) ^ (40 * (k + 1)) * (1 + configDiam a) ^ 80)) * ((1 + configDiam a) ^ 500)⁻¹) ?_)
    · simpa only [mul_assoc] using t2 I
    · rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 2 ^ (k + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
  change |jetTrace (flowKernel ε M) W (k + 1) h v| ≤ _ at t1
  have t5 : 0 ≤ (1 + sourceAmplitude ε M (M • a 0) h) ^ (40 * (k + 1)) := by positivity
  have t6 : 0 ≤ (1 + configDiam a) ^ 80 * ((1 + configDiam a) ^ 500)⁻¹ := by positivity
  clear h1 h2 h3 hs1 hs2 t2 hv
  rw [div_eq_mul_inv ((1 + sourceAmplitude ε M (M • a 0) h) ^ (40 * (k + 1)))]
  generalize (1 + sourceAmplitude ε M (M • a 0) h) ^ (40 * (k + 1)) = p at *
  generalize ((1 + configDiam a) ^ (400 + 4 * k))⁻¹ = w at *
  generalize (1 + configDiam a) ^ 80 = e at *
  generalize ((1 + configDiam a) ^ 500)⁻¹ = f at *
  generalize slotCoupling γ k = g at *
  generalize jetTrace (flowKernel ε M) W (k + 1) h v = X at *
  generalize jetDrift (flowKernel ε M) W W (k + 1) h v = Z at *
  have r1 : |X| ≤ C₁ * S * K * g * p * w := t1.trans ((by ring : _ = C₁ * S * K * g * p * (e * f)).trans_le (mul_le_mul_of_nonneg_left t3 (by positivity)))
  have r2 : |Z| ≤ 16 * (C₁ * C₃) * K ^ 2 * g * p * w := t4.trans ((by ring : _ = 16 * (C₁ * C₃) * K ^ 2 * g * p * (e * f)).trans_le (mul_le_mul_of_nonneg_left t3 (by positivity)))
  have hw : 0 ≤ w := t6.trans t3
  have r3 : 0 ≤ C₁ * S * K ^ 2 * g * p * w := by positivity
  have r4 : 0 ≤ 16 * (C₁ * C₃) * K * g * p * w := by positivity
  have r5 : |X / 2 + Z / 2| ≤ |X| + |Z| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_two]
    linarith only [abs_nonneg X, abs_nonneg Z]
  refine r5.trans ((add_le_add r1 r2).trans ?_)
  linarith only [r3, r4]

end Phi44Eps.Proofs.SourceFlow
