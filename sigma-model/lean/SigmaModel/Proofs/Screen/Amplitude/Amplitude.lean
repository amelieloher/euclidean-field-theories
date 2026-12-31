module

public import SigmaModel.Statements.Screen.Decrease
public import SigmaModel.Statements.FormCalc.Subdivision
import SigmaModel.Proofs.Screen.Amplitude.Geometry
import SigmaModel.Proofs.Screen.Amplitude.Averaging
import SigmaModel.Proofs.Screen.Amplitude.Summation

/-!
# ScreenAmplitude

The rotation amplitude estimate e.scr.amplitude (L6003–L6009).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc Bg

namespace ScreenAmplitude

private theorem level_envelope (costSub : CostSub.Stmt)
    {n L J k t w : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hJk : J ≤ k)
    (hbox : IsScreenBox t w (L ^ k)) (a : Site t w)
    {β s G : ℝ} (hβ : 0 < β) (hG : 0 ≤ G) (hs : (L ^ J : ℕ) ≤ s)
    (B : ℕ → ℝ) (hB : ∀ j ≤ J, 1 ≤ B j)
    (U : Finset (Site t w)) (hUX : U ⊆ square a (L ^ k))
    (hU : ∀ x ∈ U, costCell a (L ^ J) x ⊆ U) (g : Site t w → ℝ)
    (habs : ∀ x ∈ square a (L ^ k), |g x| ≤ 1)
    (hedge : ∀ x ∈ square a (L ^ k), ∀ y ∈ square a (L ^ k), siteDist x y = 1 →
      |g x - g y| ≤ G / (L ^ J : ℕ))
    (A : Fin n × Fin n) (hA : A ∈ planes n)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β (square a (L ^ k))) = μ)
    (hM : screenTraceBound L (L ^ J) J β B (square a (L ^ k)) μ < ⊤)
    (d : ℕ) (hd : d ≤ J) :
    let X := square a (L ^ k)
    let M := screenTraceBound L (L ^ J) J β B X μ
    let c := (1 + 4 * G) * (1 / 2 : ℝ) ^ d
    let V := rotArr (amplitude_increment a L J U g d) fun _ => planeGen A.1 A.2
    ∃ P : Config (Site t w) n → ℝ, Integrable P μ ∧
      (∀ᵐ η ∂μ, ‖boxPair (𝕜 := ℝ) β s X V η‖ ^ 2 ≤ P η) ∧
      (∫ η, P η ∂μ) ≤ c ^ 2 * U.card *
        (((n : ℝ) - 1) * screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J - d)) / β) * M.toReal := by
  classical
  dsimp only
  let X := square a (L ^ k)
  let j := J - d
  have hj := Nat.sub_le J d
  have hL₀ : 0 < L := by omega
  let F := selected_cells X a (L ^ j) U
  obtain ⟨hF, hdisj, hcover⟩ := selected_cell_properties hbox
    (pow_pos hL₀ j) (pow_pos hL₀ J) (pow_dvd_pow L hJk) (pow_dvd_pow L hj) hUX hU
  let I := ↥F
  let E (i : I) := i.val
  choose b hb hEq hbE hEU using fun i : I => hF i.val i.property
  let f := amplitude_increment a L J U g d
  let c := (1 + 4 * G) * (1 / 2 : ℝ) ^ d
  have hcard : (∑ i : I, ((E i).card : ℝ)) = U.card := by
    have he : U.card = ∑ D ∈ F, D.card := hcover ▸ Finset.card_biUnion hdisj
    rw [he]
    push_cast
    exact Finset.sum_coe_sort F (fun D => (D.card : ℝ))
  have hBn := hB j hj
  have hLp : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hr : (L : ℝ) ^ j / B j ≤ s := by
    refine (div_le_self (by positivity) hBn).trans ((pow_le_pow_right₀ hLp hj).trans ?_)
    exact_mod_cast hs
  have hf₀ (x : Site t w) (hx : ∀ i : I, x ∉ E i) : f x = 0 := by
    apply amplitude_increment_zero
    rw [← hcover]
    exact fun he => by
      obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp he
      exact hx ⟨D, hD⟩ hxD
  obtain ⟨P, hPi, hP, hPμ⟩ := subdivision_envelope costSub hn hL₀ hβ
    ((Nat.cast_pos.mpr (pow_pos hL₀ J)).trans_le hs)
    B hBn hj X μ hμ hM I E b
    (fun i i' hh => hdisj i.property i'.property (fun he => hh (Subtype.ext he)))
    (fun i => ⟨hEq i, hb i, (hEU i).trans hUX, ⟨b i, hbE i⟩⟩)
    hr f (fun i => f (b i))
    (fun i x hx => amplitude_increment_constant hbox hL₀ (pow_dvd_pow L hJk)
      g i.property x hx (b i) (hbE i))
    hf₀ c (fun i => amplitude_increment_bound hbox hL (pow_dvd_pow L hJk)
      hd g hG habs hedge (hb i))
    A hA
  rw [hcard] at hPμ
  exact ⟨P, hPi, hP, hPμ⟩

private theorem sum_envelopes {n t w L J : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β s c M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    (X U : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure (Config (Site t w) n)) (g : Site t w → ℝ) (f : ℕ → Site t w → ℝ)
    (hf : ∀ x ∈ X, (∑ d ∈ Finset.range (J + 1), f d x) = g x)
    (P : ℕ → Config (Site t w) n → ℝ)
    (hPi : ∀ d ≤ J, Integrable (P d) μ)
    (hP : ∀ d ≤ J, ∀ᵐ η ∂μ, ‖boxPair β s X (rotArr (f d) fun _ => A) η‖ ^ 2 ≤ P d η)
    (hPμ : ∀ d ≤ J, (∫ η, P d η ∂μ) ≤
      (c * (1 / 2 : ℝ) ^ d) ^ 2 * U.card *
        (((n : ℝ) - 1) * screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J - d)) / β) * M) :
    (∫ η, ‖boxPair β s X (rotArr g fun _ => A) η‖ ^ 2 ∂μ) ≤
      (16 * c ^ 2 * ((n : ℝ) - 1) * (1 + Real.log L)) * M * U.card / β := by
  let D := Finset.range (J + 1)
  have hD {d : ℕ} (hd : d ∈ D) : d ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  let N := c ^ 2 * (U.card : ℝ) * ((n : ℝ) - 1) * M / β
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hWeighted (d : ℕ) (hd : d ∈ D) :
      (∫ η, (2 : ℝ) ^ d * P d η ∂μ) ≤
        N * ((1 / 2 : ℝ) ^ d * screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J - d))) := by
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hPμ d (hD hd)) (by positivity)).trans_eq ?_
    have hpow : (2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ d) = 1 := by
      rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow]
    dsimp [N]
    calc
      _ = ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) *
          (c ^ 2 * (U.card : ℝ) * ((n : ℝ) - 1) * M / β *
            ((1 / 2 : ℝ) ^ d * screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J - d)))) := by ring
      _ = _ := by rw [hpow, one_mul]
  have hdomInt : Integrable (fun η => 2 * ∑ d ∈ D, (2 : ℝ) ^ d * P d η) μ :=
    (integrable_finsetSum D (fun d hd => (hPi d (hD hd)).const_mul _)).const_mul _
  have hdom : ∀ᵐ η ∂μ, ‖boxPair β s X (rotArr g fun _ => A) η‖ ^ 2 ≤
      2 * ∑ d ∈ D, (2 : ℝ) ^ d * P d η := by
    have he := (Finset.eventually_all D).2 (fun d hd => hP d (hD hd))
    filter_upwards [he] with η hη
    rw [amplitude_pair_sum (by omega : 0 < n) β s X η A g f (J + 1) hf]
    refine (weighted_pair_sum (J + 1) _).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      fun d hd => mul_le_mul_of_nonneg_left (hη d hd) (by positivity)) (by norm_num)
  calc
    _ ≤ ∫ η, 2 * ∑ d ∈ D, (2 : ℝ) ^ d * P d η ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hdomInt hdom
    _ = 2 * ∑ d ∈ D, ∫ η, (2 : ℝ) ^ d * P d η ∂μ := by
      rw [integral_const_mul, integral_finsetSum D fun d hd => (hPi d (hD hd)).const_mul _]
    _ ≤ 2 * ∑ d ∈ D, N * ((1 / 2 : ℝ) ^ d *
        screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J - d))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => hWeighted d hd) (by norm_num)
    _ = 2 * (N * ∑ d ∈ D, (1 / 2 : ℝ) ^ d *
        screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J - d))) := by rw [← Finset.mul_sum]
    _ ≤ 2 * (N * (8 * (1 + Real.log L))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (log_geometric_sum (J := J) hL) hN)
        (by norm_num : (0 : ℝ) ≤ 2)
    _ = _ := by dsimp [N]; ring

end ScreenAmplitude

theorem ScreenAmplitude.proof_of (costSub : CostSub.Stmt) : ScreenAmplitude.Stmt := by
  classical
  intro n L hn hL K G _ hG
  let c : ℝ := 1 + 4 * G
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL'
  refine ⟨16 * c ^ 2 * ((n : ℝ) - 1) * (1 + Real.log L), by dsimp [c]; positivity, ?_⟩
  intro β B J hβData t w k hJk hbox a A hA X r₀ s hs T g hT hg hedge μ _ hμ M hM V
  let U := T.biUnion id
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) hβData.1
  have hB (j : ℕ) (hj : j ≤ J) := (hβData.2.2 j hj).1
  obtain ⟨hUX, hU⟩ := ScreenAmplitude.selected_union hbox
    (pow_pos (by omega : 0 < L) J) (pow_dvd_pow L hJk) hT
  let f := ScreenAmplitude.amplitude_increment a L J U g
  have hf (x : Site t w) (hx : x ∈ X) : (∑ d ∈ Finset.range (J + 1), f d x) = g x := by
    rw [ScreenAmplitude.amplitude_increments_sum hbox a L J U g hUX
      (fun y hy => (hg y hy).2), ite_eq_left hx]
  have hex (d : ℕ) : ∃ P : Config (Site t w) n → ℝ, d ≤ J →
      Integrable P μ ∧
      (∀ᵐ η ∂μ, ‖boxPair β s X (rotArr (f d) fun _ => planeGen A.1 A.2) η‖ ^ 2 ≤ P η) ∧
      (∫ η, P η ∂μ) ≤ (c * (1 / 2 : ℝ) ^ d) ^ 2 * U.card *
        (((n : ℝ) - 1) * screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J - d)) / β) * M.toReal := by
    by_cases hd : d ≤ J
    · obtain ⟨P, hP⟩ := ScreenAmplitude.level_envelope costSub hn hL hJk hbox a hβ hG hs B hB
        U hUX hU g (fun x hx => (hg x hx).1) hedge A hA μ hμ hM d hd
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose P hP using hex
  exact ScreenAmplitude.sum_envelopes hn hL hβ ENNReal.toReal_nonneg X U
    (planeGen A.1 A.2) μ g f hf P (fun d hd => (hP d hd).1)
    (fun d hd => (hP d hd).2.1) (fun d hd => (hP d hd).2.2)

end SigmaModel
