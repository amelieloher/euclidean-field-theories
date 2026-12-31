module

public import Phi44Eps.Proofs.S7.Bounds.Pins
public import Phi44Eps.Proofs.S9.Derivatives.Setup
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Scaled.Reindex
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.LogZ.Cumulants

/-!
# Sums over configurations with one weighted point

Paper `paper/phi44eps.tex`, lines 2879–2888. At zero source a cumulant of pairings is a finite sum of cumulants of spins (`abs_logZDeriv_le_sum`). The signed cumulants are nonnegative and invariant under translations,
so a sum over all configurations with a weight `u ≥ 0` at the point `i₀` is at most `∑ u` times the sum over the configurations with `i₀` at the origin (`sum_le_of_pinned`). The latter are bounded by Proposition 9.1
(`WeakData.sum_moment_le`, `WeakData.sum_quartic_le`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Derivatives

open Present

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A sum with a weight at the point `i₀`, for a function `P ≥ 0` of configurations modulo translations. -/
theorem sum_le_of_pinned {P : (ι → Site) → ℝ} (hP : ∀ y, 0 ≤ P y) (hsh : Shift P) (i₀ : ι) (hs : Summable fun y : Pin i₀ => P y.1) {T : ℝ} (hT : ∑' y : Pin i₀, P y.1 ≤ T)
    {u : Site → ℝ} (hu : ∀ z, 0 ≤ u z) (s : Finset Site) : ∑ y : ι → s, P (fun i => y i) * u (y i₀) ≤ (∑ z ∈ s, u z) * T := by
  rw [← Fintype.sum_fiberwise (fun y : ι → s => y i₀), ← sum_coe_sort s, sum_mul]
  refine sum_le_sum fun z _ => ?_
  have h1 : ∑ y : {y : ι → s // y i₀ = z}, P (fun i => y.1 i) * u (y.1 i₀) = (∑ y : {y : ι → s // y i₀ = z}, P fun i => y.1 i) * u z := by
    rw [sum_mul]
    exact sum_congr rfl fun y _ => by rw [y.2]
  rw [h1, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hT) (hu z)
  let e : {y : ι → s // y i₀ = z} → Pin i₀ := fun y => ⟨fun i => (y.1 i : Site) - z, by simp [y.2]⟩
  have he : Function.Injective e := fun y y' h => Subtype.ext (funext fun i => Subtype.ext (sub_left_injective (congrFun (congrArg Subtype.val h) i)))
  have h2 := tsum_comp_le_tsum_of_inj hs (fun y => hP y.1) he
  rw [tsum_fintype] at h2
  refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) h2
  exact (hsh.sub (fun i => (y.1 i : Site)) z).symm

omit [Fintype ι] [DecidableEq ι] in
/-- The configurations with labels `ι` and the point `i₀` at the origin, as the families of the statements. -/
theorem summable_pin {m : ℕ} {F : (Fin m → Site) → ℝ} (hF : Shift F) (e : ι ≃ Fin m) (i₀ : ι) (hs : Summable fun x : PinnedFamily Site m => F x.1) :
    Summable fun y : Pin i₀ => F (y.1 ∘ e.symm) := by
  let E := (pinReindex e i₀).trans ((pinMove (e i₀) ⟨0, Nat.zero_lt_of_lt (e i₀).2⟩).trans (pinnedEquiv (Nat.zero_lt_of_lt (e i₀).2)).symm)
  refine (E.summable_iff.2 hs).congr fun y => ?_
  exact hF.sub (y.1 ∘ e.symm) _

omit [Fintype ι] [DecidableEq ι] in
theorem siteDiam_shift : Shift (siteDiam : (ι → Site) → ℝ) := fun x v => by
  have h : (Set.range fun i => siteToSpace (x i + v)) = (IsometryEquiv.addRight (siteToSpace v)) '' Set.range fun i => siteToSpace (x i) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    ext k
    simp [siteToSpace]
  rw [siteDiam, siteDiam, configDiam, configDiam, h]
  exact (IsometryEquiv.addRight (siteToSpace v)).diam_image _

omit [Fintype ι] [DecidableEq ι] in
theorem siteDiam_comp_equiv {κ : Type} (e : κ ≃ ι) (x : ι → Site) : siteDiam (x ∘ e) = siteDiam x := by
  rw [siteDiam, siteDiam, configDiam, configDiam]
  exact congrArg Metric.diam (e.surjective.range_comp fun i => siteToSpace (x i))

variable {c C ε : ℝ} {Cnk : ℕ → ℕ → ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem Decaying.cumulant_nonneg (H : Decaying c C ε g lam R) (h2 : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι) (y : ι → Site) :
    0 ≤ signedCumulant (cutLaw ε g lam R 0) y :=
  (freeStateCumulantSigns g (-lam) _ H.param H.kernel_cut).2.2 ι y h2 h0

theorem Decaying.cumulant_shift (H : Decaying c C ε g lam R) : Shift (signedCumulant (cutLaw ε g lam R 0) : (ι → Site) → ℝ) := fun y v =>
  Scaled.cumulant_translate ⟨H.eps.1, H.eps.2, H.param⟩ H.pos y v

/-- A cumulant of pairings at zero source is bounded by a finite sum of cumulants of spins. -/
theorem Decaying.abs_logZDeriv_le_sum (H : Decaying c C ε g lam R) (h2 : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι) {s : Finset Site} {k : ι → Field}
    (hk : ∀ i z, z ∉ s → k i z = 0) :
    |logZDeriv (cutLaw ε g lam R 0) k| ≤ ∑ y : ι → s, signedCumulant (cutLaw ε g lam R 0) (fun i => (y i : Site)) * ∏ i, |k i (y i)| := by
  have hμ := (H.facts (isSource_of_finite (q := 0) (by simp))).2.1
  have := hμ.1
  have h1 : logZDeriv (cutLaw ε g lam R 0) k = ∑ y : ι → s, (∏ i, k i (y i)) * jointCumulant (cutLaw ε g lam R 0) fun i φ => φ (y i) := by
    rw [← (jointCumulantMultilinear Field (cutLaw ε g lam R 0) ι s (fun i z => k i z) (fun _ z φ => φ z) fun y Q =>
      (GrowingSource.isLocal_prod Q fun i => GrowingSource.isLocal_apply (y i : Site)).integrable hμ).2]
    unfold logZDeriv
    congr 1
    funext i φ
    rw [LogZ.fieldPairing_eq_linearSum (hk i), linearSum, sum_coe_sort s fun z => k i z * φ z]
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => le_of_eq ?_)
  have h3 : |jointCumulant (cutLaw ε g lam R 0) fun i φ => φ (y i)| = signedCumulant (cutLaw ε g lam R 0) fun i => (y i : Site) := by
    rw [← abs_of_nonneg (H.cumulant_nonneg h2 h0 fun i => (y i : Site)), signedCumulant, abs_mul, abs_neg_one_pow, one_mul]
  rw [abs_mul, h3, abs_prod, mul_comm]

/-- **(e.src.moments)** for the sums with a weight at one point. -/
theorem WeakData.sum_moment_le (H : WeakData c C Cnk ε g lam R) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hι : Fintype.card ι = 2 * n) (i₀ : ι) {u : Site → ℝ} (hu : ∀ z, 0 ≤ u z)
    (s : Finset Site) :
    ∑ y : ι → s, (1 + siteDiam (fun i => (y i : Site)) / R) ^ k * signedCumulant (cutLaw ε g lam R 0) (fun i => (y i : Site)) * u (y i₀) ≤
      (∑ z ∈ s, u z) * (Cnk n k * runningCoupling ε g lam R ^ (n - 1) * R ^ (alphaExp ε + ((n : ℝ) - 1) * (3 + alphaExp ε))) := by
  obtain ⟨h1, h2⟩ := H.moments n k hn
  let F : (Fin (2 * n) → Site) → ℝ := fun x => (1 + siteDiam x / R) ^ k * signedCumulant (cutLaw ε g lam R 0) x
  have hF : Shift F := fun x v => by simp only [F, siteDiam_shift x v, H.cumulant_shift x v]
  let e : ι ≃ Fin (2 * n) := Fintype.equivFinOfCardEq hι
  let P : (ι → Site) → ℝ := fun y => (1 + siteDiam y / R) ^ k * signedCumulant (cutLaw ε g lam R 0) y
  have hPF (y : ι → Site) : F (y ∘ e.symm) = P y := by simp only [F, P, siteDiam_comp_equiv, FlowEquations.signedCumulant_comp_equiv]
  have hd (y : ι → Site) : 0 ≤ siteDiam y := Metric.diam_nonneg
  have h3 := summable_pin hF e i₀ h1
  have h4 := tsum_pin_fin hF e i₀
  simp only [hPF] at h3 h4
  refine sum_le_of_pinned (P := P) (fun y => mul_nonneg (pow_nonneg ?_ k) (H.cumulant_nonneg (by simp [hι]) (by omega) y)) (fun y v => ?_) i₀ h3 (h4.trans_le h2) hu s
  · have := hd y
    have := H.pos
    positivity
  · simp only [P, siteDiam_shift y v, H.cumulant_shift y v]

/-- The second bound of **(e.src.tree)**, without its exponential weight, for the sums with a weight at one point. -/
theorem WeakData.sum_quartic_le (H : WeakData c C Cnk ε g lam R) (hc : 0 ≤ c) {u : Site → ℝ} (hu : ∀ z, 0 ≤ u z) (s : Finset Site) :
    ∑ y : Fin 4 → s, signedCumulant (cutLaw ε g lam R 0) (fun i => (y i : Site)) * u (y 0) ≤
      (∑ z ∈ s, u z) * (C * runningCoupling ε g lam R * R ^ (3 + 2 * alphaExp ε)) := by
  obtain ⟨h1, h2⟩ := H.quartic
  have h0 (x : Fin 4 → Site) : 0 ≤ signedCumulant (cutLaw ε g lam R 0) x := H.cumulant_nonneg (by decide) (by decide) x
  have hle (x : PinnedFamily Site 4) : signedCumulant (cutLaw ε g lam R 0) x.1 ≤ Real.exp (c * siteDiam x.1 / R) * signedCumulant (cutLaw ε g lam R 0) x.1 :=
    le_mul_of_one_le_left (h0 _) (Real.one_le_exp (div_nonneg (mul_nonneg hc Metric.diam_nonneg) H.pos.le))
  have h3 : Summable fun x : PinnedFamily Site 4 => signedCumulant (cutLaw ε g lam R 0) x.1 := .of_nonneg_of_le (fun x => h0 _) hle h1
  have hsh : Shift (signedCumulant (cutLaw ε g lam R 0) : (Fin 4 → Site) → ℝ) := H.cumulant_shift
  refine sum_le_of_pinned h0 hsh 0 (summable_pin hsh (Equiv.refl _) 0 h3) (((tsum_pin_fin hsh (Equiv.refl _) 0).trans_le ?_)) hu s
  exact (h3.tsum_le_tsum hle h1).trans h2

end Phi44Eps.Proofs.Derivatives
