module

public import Phi44Eps.Proofs.S8.Response.Pairs
public import Phi44Eps.Proofs.S8.Response.Window
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S7.Flow.Box

/-!
# The sums of the products as polynomials in the sums of the cumulants

Paper `paper/phi44eps.tex`, lines 2331–2336 and 2349–2355, with real numbers. For a kernel `P ≥ 0` with the total mass `p` and the second moment `m`:

* `n = 1`: `2pX²`, and with the weight `|x₁-x₂|²`: `4pXM + 2mX²`;
* `n = 2`: `8pXV₂`, and with the weight `|x₁-x₂|²`: `8pXD + 4(pM + mX)V₂`;
* `n = 3`: `12pXV₃ + 20pV₂²`.

Here `X`, `V₂`, `V₃` are the sums of the cumulants, `M` and `D` the sums of `V₁` and `V₂` with the weight `|x₁-x₂|²`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.InsertionResponse

/-! ### The weights -/

/-- The weight `1`. -/
@[expose] def wOne (n : ℕ) : (Fin (2 * n) → Site) → ℝ := fun _ => 1

/-- The weight `|x₁-x₂|²` for two points. -/
@[expose] noncomputable def wDist₁ (x : Fin (2 * 1) → Site) : ℝ := siteNorm (x (0 : Fin 2) - x (1 : Fin 2)) ^ 2

/-- The weight `|x₁-x₂|²` for four points. -/
@[expose] noncomputable def wDist₂ (x : Fin (2 * 2) → Site) : ℝ := siteNorm (x (0 : Fin 4) - x (1 : Fin 4)) ^ 2

theorem isSlow_of_le {m : ℕ} {W : (Fin m → Site) → ℝ} {a : ℝ} (h0 : ∀ x, 0 ≤ W x) (h : ∀ x, W x ≤ a) : IsSlow W :=
  ⟨h0, fun _ hc => ⟨|a|, abs_nonneg _, fun x => (h x).trans ((le_abs_self a).trans (le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg hc.le (Real.iSup_nonneg fun _ => norm_nonneg _)))))⟩⟩

theorem wOne_nonneg (n : ℕ) (x : Fin (2 * n) → Site) : 0 ≤ wOne n x := zero_le_one

theorem wDist₁_nonneg (x : Fin (2 * 1) → Site) : 0 ≤ wDist₁ x := sq_nonneg _

theorem wDist₂_nonneg (x : Fin (2 * 2) → Site) : 0 ≤ wDist₂ x := sq_nonneg _

theorem isSlow_one (n : ℕ) : IsSlow (wOne n) := isSlow_of_le (a := 1) (fun _ => zero_le_one) fun _ => le_rfl

private theorem isSlow_dist {m : ℕ} (u v : Fin m) : IsSlow fun x : Fin m → Site => siteNorm (x u - x v) ^ 2 := by
  refine ⟨fun _ => sq_nonneg _, fun c hc => ⟨8 / c ^ 2, by positivity, fun x => ?_⟩⟩
  have h1 (i : Fin m) : siteNorm (x i) ≤ familyNorm x := le_ciSup (Finite.bddAbove_range fun i => siteNorm (x i)) i
  have h2 : siteNorm (x u - x v) ≤ siteNorm (x u) + siteNorm (x v) := by
    have h := Sources.siteNorm_add_le (x u) (0 - x v)
    rwa [Sources.siteNorm_sub_comm 0, sub_zero, add_sub, add_zero] at h
  have h0 : 0 ≤ familyNorm x := Real.iSup_nonneg fun _ => norm_nonneg _
  have h3 : siteNorm (x u - x v) ^ 2 ≤ (2 * familyNorm x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h2.trans (by linarith [h1 u, h1 v])) 2
  have h4 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le h0)
  have h5 : (c * familyNorm x) ^ 2 / 2 ≤ Real.exp (c * familyNorm x) := by linarith [mul_nonneg hc.le h0]
  calc _ ≤ (2 * familyNorm x) ^ 2 := h3
    _ = 8 / c ^ 2 * ((c * familyNorm x) ^ 2 / 2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

theorem isSlow_dist₁ : IsSlow wDist₁ := isSlow_dist (m := 2) 0 1

theorem isSlow_dist₂ : IsSlow wDist₂ := isSlow_dist (m := 4) 0 1

/-! ### The sums in `[0,∞]` and in `ℝ` -/

variable {μ : Measure Field} {P : Site → ℝ} {p m : ℝ}

private theorem toReal_tsum {T : Type} {f : T → ℝ} (h : ∀ t, 0 ≤ f t) : (∑' t, ENNReal.ofReal (f t)).toReal = ∑' t, f t := by
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun t => ENNReal.toReal_ofReal (h t)

private theorem cumulant_nonneg (hμ : IsGood μ) {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → Site) : 0 ≤ signedCumulant μ x := hμ.nonneg _ (by simp) (by simp; omega) x

private theorem wSum_ofReal {n : ℕ} {W : (Fin (2 * n) → Site) → ℝ} (hW : ∀ x, 0 ≤ W x) :
    wSum μ n (fun x => ENNReal.ofReal (W x)) = ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (W x.1 * signedCumulant μ x.1) :=
  tsum_congr fun x => (ENNReal.ofReal_mul (hW x.1)).symm

theorem rSum_nonneg (hμ : IsGood μ) {n : ℕ} (hn : 1 ≤ n) {W : (Fin (2 * n) → Site) → ℝ} (hW : ∀ x, 0 ≤ W x) : 0 ≤ rSum μ n W :=
  tsum_nonneg fun _ => mul_nonneg (hW _) (cumulant_nonneg hμ hn _)

private theorem toReal_wSum (hμ : IsGood μ) {n : ℕ} (hn : 1 ≤ n) {W : (Fin (2 * n) → Site) → ℝ} (hW : ∀ x, 0 ≤ W x) :
    (wSum μ n fun x => ENNReal.ofReal (W x)).toReal = rSum μ n W := by
  rw [wSum_ofReal hW, toReal_tsum fun x => mul_nonneg (hW _) (cumulant_nonneg hμ hn _), rSum]

private theorem wSum_eq (hμ : IsGood μ) {n : ℕ} (hn : 1 ≤ n) {W : (Fin (2 * n) → Site) → ℝ} (hW : ∀ x, 0 ≤ W x)
    (h : Summable fun x : PinnedFamily Site (2 * n) => W x.1 * signedCumulant μ x.1) : wSum μ n (fun x => ENNReal.ofReal (W x)) = ENNReal.ofReal (rSum μ n W) := by
  rw [wSum_ofReal hW, rSum, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hW _) (cumulant_nonneg hμ hn _)) h]

theorem pairs_nonneg (hμ : IsGood μ) {ι : Type} [Fintype ι] [DecidableEq ι] (h2 : Even (Fintype.card ι)) (x : ι → Site) (a b : Site) : 0 ≤ insertionPairs μ x a b :=
  Finset.sum_nonneg fun B hB => mul_nonneg (hμ.nonneg (Option B) (FlowEquations.even_card_option (Finset.mem_filter.1 hB).2 (Fintype.card_coe B)) (by simp) _)
    (hμ.nonneg (Option (Bᶜ : Finset ι)) (FlowEquations.even_card_option (FlowEquations.odd_compl h2 (Finset.mem_filter.1 hB).2) (Fintype.card_coe _)) (by simp) _)

private theorem toReal_wPairs (hμ : IsGood μ) (hP0 : ∀ z, 0 ≤ P z) {n : ℕ} {W : (Fin (2 * n) → Site) → ℝ} (hW : ∀ x, 0 ≤ W x) :
    (wPairs μ n P fun x => ENNReal.ofReal (W x)).toReal = rPairs μ n P W := by
  rw [rPairs, ← toReal_tsum fun t => mul_nonneg (hW _) (mul_nonneg (hP0 _) (pairs_nonneg hμ (by simp) _ _ _))]
  exact congrArg ENNReal.toReal (tsum_congr fun t => (ENNReal.ofReal_mul (hW _)).symm)

private theorem mass_eq (hP0 : ∀ z, 0 ≤ P z) (hp : HasSum P p) : mass P = ENNReal.ofReal p := by
  rw [mass, ← ENNReal.ofReal_tsum_of_nonneg hP0 hp.summable, hp.tsum_eq]

private theorem moment_eq (hP0 : ∀ z, 0 ≤ P z) (hm : HasSum (fun z => P z * siteNorm z ^ 2) m) : moment P = ENNReal.ofReal m := by
  rw [← hm.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (hP0 z) (sq_nonneg _)) hm.summable]
  exact tsum_congr fun z => (ENNReal.ofReal_mul (hP0 z)).symm

private theorem one_eq (n : ℕ) : (fun _ : Fin (2 * n) → Site => (1 : ℝ≥0∞)) = fun x => ENNReal.ofReal (wOne n x) := by simp [wOne]

/-! ### The products -/

theorem rPairs_one (hμ : IsGood μ) (hP0 : ∀ z, 0 ≤ P z) (hp : HasSum P p) : rPairs μ 1 P (wOne 1) = 2 * (p * rSum μ 1 (wOne 1) ^ 2) := by
  have h := congrArg ENNReal.toReal (wPairs_one hμ hP0)
  rw [mass_eq hP0 hp, one_eq, toReal_wPairs hμ hP0 (wOne_nonneg 1)] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_wSum hμ le_rfl (wOne_nonneg 1), ENNReal.toReal_ofReal (hp.nonneg hP0),
    ENNReal.toReal_ofNat]

theorem rPairs_two (hμ : IsGood μ) (hP0 : ∀ z, 0 ≤ P z) (hP : ∀ z, P (-z) = P z) (hp : HasSum P p) :
    rPairs μ 2 P (wOne 2) = 8 * (p * rSum μ 1 (wOne 1) * rSum μ 2 (wOne 2)) := by
  have h := congrArg ENNReal.toReal (wPairs_two hμ hP0 hP)
  rw [mass_eq hP0 hp, one_eq, one_eq, toReal_wPairs hμ hP0 (wOne_nonneg 2)] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_wSum hμ le_rfl (wOne_nonneg 1), toReal_wSum hμ one_le_two (wOne_nonneg 2),
    ENNReal.toReal_ofReal (hp.nonneg hP0), ENNReal.toReal_ofNat]

private theorem scalar_three {p X V₂ V₃ : ℝ} (hp : 0 ≤ p) (hX : 0 ≤ X) (h2 : 0 ≤ V₂) (h3 : 0 ≤ V₃) :
    (12 * (ENNReal.ofReal p * ENNReal.ofReal X * ENNReal.ofReal V₃) + 20 * (ENNReal.ofReal p * ENNReal.ofReal V₂ ^ 2)).toReal = 12 * (p * X * V₃) + 20 * (p * V₂ ^ 2) := by
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hX, ENNReal.toReal_ofReal h2, ENNReal.toReal_ofReal h3]

private theorem scalar_dist₁ {p m X M : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) (hX : 0 ≤ X) (hM : 0 ≤ M) :
    (4 * (ENNReal.ofReal p * ENNReal.ofReal X * ENNReal.ofReal M) + 2 * (ENNReal.ofReal m * ENNReal.ofReal X ^ 2)).toReal = 4 * (p * X * M) + 2 * (m * X ^ 2) := by
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hX, ENNReal.toReal_ofReal hm, ENNReal.toReal_ofReal hM]

private theorem scalar_dist₂ {p m X M V D : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) (hX : 0 ≤ X) (hM : 0 ≤ M) (hV : 0 ≤ V) (hD : 0 ≤ D) :
    (8 * (ENNReal.ofReal p * ENNReal.ofReal X * ENNReal.ofReal D) +
      4 * ((ENNReal.ofReal p * ENNReal.ofReal M + ENNReal.ofReal m * ENNReal.ofReal X) * ENNReal.ofReal V)).toReal = 8 * (p * X * D) + 4 * ((p * M + m * X) * V) := by
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hX, ENNReal.toReal_ofReal hm, ENNReal.toReal_ofReal hM,
    ENNReal.toReal_ofReal hV, ENNReal.toReal_ofReal hD]

/-- The weighted sums that occur in the flow equations converge. -/
structure Converge (μ : Measure Field) : Prop where
  one : Summable fun x : PinnedFamily Site (2 * 1) => wOne 1 x.1 * signedCumulant μ x.1
  two : Summable fun x : PinnedFamily Site (2 * 2) => wOne 2 x.1 * signedCumulant μ x.1
  three : Summable fun x : PinnedFamily Site (2 * 3) => wOne 3 x.1 * signedCumulant μ x.1
  dist₁ : Summable fun x : PinnedFamily Site (2 * 1) => wDist₁ x.1 * signedCumulant μ x.1
  dist₂ : Summable fun x : PinnedFamily Site (2 * 2) => wDist₂ x.1 * signedCumulant μ x.1

theorem rPairs_three (hc : Converge μ) (hμ : IsGood μ) (hP0 : ∀ z, 0 ≤ P z) (hP : ∀ z, P (-z) = P z) (hp : HasSum P p) :
    rPairs μ 3 P (wOne 3) = 12 * (p * rSum μ 1 (wOne 1) * rSum μ 3 (wOne 3)) + 20 * (p * rSum μ 2 (wOne 2) ^ 2) := by
  have h3 : 1 ≤ 3 := by norm_num
  have h := congrArg ENNReal.toReal (wPairs_three hμ hP0 hP)
  rw [mass_eq hP0 hp, one_eq, one_eq, one_eq, toReal_wPairs hμ hP0 (wOne_nonneg 3), wSum_eq hμ le_rfl (wOne_nonneg 1) hc.one,
    wSum_eq hμ one_le_two (wOne_nonneg 2) hc.two, wSum_eq hμ h3 (wOne_nonneg 3) hc.three] at h
  exact h.trans (scalar_three (hp.nonneg hP0) (rSum_nonneg hμ le_rfl (wOne_nonneg 1)) (rSum_nonneg hμ one_le_two (wOne_nonneg 2)) (rSum_nonneg hμ h3 (wOne_nonneg 3)))

theorem rPairs_dist₁ (hc : Converge μ) (hμ : IsGood μ) (hP0 : ∀ z, 0 ≤ P z) (hP : ∀ z, P (-z) = P z) (hp : HasSum P p)
    (hm : HasSum (fun z => P z * siteNorm z ^ 2) m) :
    rPairs μ 1 P wDist₁ = 4 * (p * rSum μ 1 (wOne 1) * rSum μ 1 wDist₁) + 2 * (m * rSum μ 1 (wOne 1) ^ 2) := by
  have h := congrArg ENNReal.toReal (wPairs_one_dist hμ hP0 hP)
  rw [mass_eq hP0 hp, moment_eq hP0 hm, one_eq, show distOne = fun x => ENNReal.ofReal (wDist₁ x) from rfl, toReal_wPairs hμ hP0 wDist₁_nonneg,
    wSum_eq hμ le_rfl (wOne_nonneg 1) hc.one, wSum_eq hμ le_rfl wDist₁_nonneg hc.dist₁] at h
  exact h.trans (scalar_dist₁ (hp.nonneg hP0) (hm.nonneg fun z => mul_nonneg (hP0 z) (sq_nonneg _)) (rSum_nonneg hμ le_rfl (wOne_nonneg 1))
    (rSum_nonneg hμ le_rfl wDist₁_nonneg))

theorem rPairs_dist₂ (hc : Converge μ) (hμ : IsGood μ) (hP0 : ∀ z, 0 ≤ P z) (hP : ∀ z, P (-z) = P z) (hp : HasSum P p)
    (hm : HasSum (fun z => P z * siteNorm z ^ 2) m) :
    rPairs μ 2 P wDist₂ = 8 * (p * rSum μ 1 (wOne 1) * rSum μ 2 wDist₂) +
      4 * ((p * rSum μ 1 wDist₁ + m * rSum μ 1 (wOne 1)) * rSum μ 2 (wOne 2)) := by
  have h := congrArg ENNReal.toReal (wPairs_two_dist hμ hP0 hP)
  rw [mass_eq hP0 hp, moment_eq hP0 hm, one_eq, one_eq, show distOne = fun x => ENNReal.ofReal (wDist₁ x) from rfl,
    show distTwo = fun x => ENNReal.ofReal (wDist₂ x) from rfl, toReal_wPairs hμ hP0 wDist₂_nonneg, wSum_eq hμ le_rfl (wOne_nonneg 1) hc.one,
    wSum_eq hμ one_le_two (wOne_nonneg 2) hc.two, wSum_eq hμ le_rfl wDist₁_nonneg hc.dist₁, wSum_eq hμ one_le_two wDist₂_nonneg hc.dist₂] at h
  exact h.trans (scalar_dist₂ (hp.nonneg hP0) (hm.nonneg fun z => mul_nonneg (hP0 z) (sq_nonneg _)) (rSum_nonneg hμ le_rfl (wOne_nonneg 1))
    (rSum_nonneg hμ le_rfl wDist₁_nonneg) (rSum_nonneg hμ one_le_two (wOne_nonneg 2)) (rSum_nonneg hμ one_le_two wDist₂_nonneg))

end Phi44Eps.Proofs.InsertionResponse
