module

public import Phi44Eps.Statements.S9.SourceStatements
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S9.TaylorSeries.Pairing
import Phi44Eps.Proofs.S9.TaylorSeries.Tilted

/-!
# The Taylor series at zero source (Lemma 9.5)

Paper `paper/phi44eps.tex`, lines 2836–2857. The bound (e.src.LY) is the theorem of Lee and Yang for `⟨f,φ⟩`. For (e.src.series) the paper takes a complex function `h + ∑ t_i q_i`, and then the derivative
in `t`. Here the cumulant `cum_{R,th}(⟨q₁,φ⟩,…,⟨q_ℓ,φ⟩)` is a function of the single real variable `t`; it is analytic on `ℝ`, its Taylor coefficient of order `m` at zero is
`cum_R(⟨q₁,φ⟩,…,⟨q_ℓ,φ⟩,⟨h,φ⟩,…,⟨h,φ⟩)/m!`, and for `m + ℓ = 2n ≥ 4` this is at most `((2n)!/(n m!)) κ^{2n}` with `κ = (-cum₄(⟨f,φ⟩)/12)^{1/4} < 1`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace TaylorSeries

/-- `(m+l)!/m! ≤ (l+1)^l (m+1)^l`. -/
private theorem factorial_ratio_le (m l : ℕ) : ((m + l).factorial : ℝ) / m.factorial ≤ ((l : ℝ) + 1) ^ l * ((m : ℝ) + 1) ^ l := by
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hm, ← mul_pow, mul_comm, ← Nat.factorial_mul_ascFactorial]
  have h1 : (m + 1).ascFactorial l ≤ ((l + 1) * (m + 1)) ^ l := (Nat.ascFactorial_le_pow_add m l).trans (Nat.pow_le_pow_left (by nlinarith) l)
  push_cast
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hm.le

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} {s : Finset Site} {f h : Field} {l : ℕ} {q : Fin l → Field}

/-- The Taylor coefficients decrease geometrically. -/
private theorem coefficient_bound (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x, x ∉ s → f x = 0)
    (hX0 : 0 ≤ -logZDeriv (freeState g b J 0) (fun _ : Fin 4 => f)) (hX : -logZDeriv (freeState g b J 0) (fun _ : Fin 4 => f) < 12)
    (hh : ∀ x, |h x| ≤ f x) (hq : ∀ i x, |q i x| ≤ f x) {m : ℕ} (hm : 4 ≤ m) :
    |logZDeriv (freeState g b J 0) (Sum.elim q fun _ : Fin m => h) / m.factorial| ≤
      ((l : ℝ) + 1) ^ l * ((m : ℝ) + 1) ^ l * ((-logZDeriv (freeState g b J 0) (fun _ : Fin 4 => f) / 12) ^ (1 / 4 : ℝ)) ^ m := by
  obtain ⟨H, hE, hV⟩ := freeStateCumulantSigns g b J hgb hJ
  set X := -logZDeriv (freeState g b J 0) (fun _ : Fin 4 => f) / 12 with hXdef
  have hX0' : 0 ≤ X := by positivity
  have hX1 : X ≤ 1 := by rw [hXdef]; linarith
  have hκ0 : 0 ≤ X ^ (1 / 4 : ℝ) := Real.rpow_nonneg hX0' _
  have hκ1 : X ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hX0' hX1 (by norm_num)
  have hk : ∀ i x, |(Sum.elim q fun _ : Fin m => h) i x| ≤ f x := by
    rintro (i | i) x
    · exact hq i x
    · exact hh x
  have hcard : Fintype.card (Fin l ⊕ Fin m) = l + m := by simp
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rcases Nat.even_or_odd (l + m) with he | ho
  · obtain ⟨n, hn⟩ := he.two_dvd
    have hn2 : 2 ≤ n := by omega
    have h1 := abs_logZDeriv_le hE (fun x => hV _ x (by rwa [hcard]) (by rw [hcard]; omega)) hf hk
    have h2 : logZDeriv (freeState g b J 0) (fun _ : Fin l ⊕ Fin m => f) = logZDeriv (freeState g b J 0) fun _ : Fin (2 * n) => f :=
      LogLaplace.jointCumulant_equiv (freeState g b J 0) (Fintype.equivFinOfCardEq (hcard.trans hn)) fun (_ : Fin (2 * n)) φ => fieldPairing f φ
    rw [h2, hcard, hn, Nat.mul_div_cancel_left n two_pos] at h1
    have h3 := h1.trans (pairing_leeYang hgb hJ H hf0 hf hn2)
    rw [← hXdef] at h3
    have h4 : X ^ ((n : ℝ) / 2) = (X ^ (1 / 4 : ℝ)) ^ (l + m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0', hn]
      congr 1
      push_cast
      ring
    have h5 : ((2 * n).factorial : ℝ) / n ≤ (2 * n).factorial := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ n))
    have h6 : (X ^ (1 / 4 : ℝ)) ^ (l + m) ≤ (X ^ (1 / 4 : ℝ)) ^ m := pow_le_pow_of_le_one hκ0 hκ1 (Nat.le_add_left m l)
    have h7 := factorial_ratio_le m l
    rw [add_comm m l, hn] at h7
    rw [abs_div, abs_of_pos hfac]
    calc _ ≤ ((2 * n).factorial : ℝ) * (X ^ (1 / 4 : ℝ)) ^ m / m.factorial := by
          refine div_le_div_of_nonneg_right (h3.trans ?_) hfac.le
          rw [h4]
          exact mul_le_mul h5 h6 (pow_nonneg hκ0 _) (Nat.cast_nonneg _)
      _ = ((2 * n).factorial : ℝ) / m.factorial * (X ^ (1 / 4 : ℝ)) ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 (pow_nonneg hκ0 _)
  · rw [logZDeriv_eq_zero_of_odd (s := s) hgb.1 H (fun i x hx => abs_nonpos_iff.1 ((hk i x).trans_eq (hf x hx))) (by rwa [hcard]), zero_div, abs_zero]
    positivity

/-- **(e.src.series)**, with the terms of all orders `m = 2n - ℓ` and `m = 2n + 1 - ℓ`; the latter vanish. -/
private theorem hasSum_all_orders (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x, x ∉ s → f x = 0)
    (hX0 : 0 ≤ -logZDeriv (freeState g b J 0) (fun _ : Fin 4 => f)) (hX : -logZDeriv (freeState g b J 0) (fun _ : Fin 4 => f) < 12)
    (hl : 1 ≤ l) (hh : ∀ x, |h x| ≤ f x) (hq : ∀ i x, |q i x| ≤ f x) :
    HasSum (fun m : ℕ => logZDeriv (freeState g b J 0) (Sum.elim q fun _ : Fin m => h) / m.factorial)
      (logZDeriv ((freeState g b J 0).tilted (fieldPairing h)) q) := by
  have hE := (freeStateCumulantSigns g b J hgb hJ).2.1
  have := hE.1
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hh0 (x : Site) (hx : x ∉ s) : h x = 0 := abs_nonpos_iff.1 ((hh x).trans_eq (hf x hx))
  have hq0 (i : Fin l) (x : Site) (hx : x ∉ s) : q i x = 0 := abs_nonpos_iff.1 ((hq i x).trans_eq (hf x hx))
  have hm {k : Field} (hk : ∀ x, x ∉ s → k x = 0) : AEMeasurable (fieldPairing k) (freeState g b J 0) := by
    rw [funext (fieldPairing_eq_linearSum hk)]
    exact (GrowingSource.isLocal_linearSum s k).continuous.measurable.aemeasurable
  have hexp (θ : Fin l → ℝ) (t : ℝ) : Integrable (fun φ => Real.exp (t * fieldPairing h φ + ∑ i, θ i * fieldPairing (q i) φ)) (freeState g b J 0) := by
    have h1 := (GrowingSource.isLocal_exp_linearSum s fun x => t * h x + ∑ i, θ i * q i x).integrable hE
    refine h1.congr (.of_forall fun φ => congrArg Real.exp ?_)
    simp only [fieldPairing_eq_linearSum hh0, fieldPairing_eq_linearSum (hq0 _), linearSum, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have e (m : ℕ) : (fun i φ => fieldPairing ((Sum.elim q fun _ : Fin m => h) i) φ) = Sum.elim (fun i => fieldPairing (q i)) fun _ : Fin m => fieldPairing h := by
    funext i
    rcases i with i | i <;> rfl
  have key := hasSum_cumulant_tilted (μ := freeState g b J 0) (F := fun i => fieldPairing (q i)) (H := fieldPairing h) (fun i => hm (hq0 i)) (hm hh0) hexp
    (C := ((l : ℝ) + 1) ^ l) (k := l) (n₀ := 4) (ρ := (-logZDeriv (freeState g b J 0) (fun _ : Fin 4 => f) / 12) ^ (1 / 4 : ℝ))
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_lt_one (by positivity) (by linarith) (by norm_num)) fun m hm => by
      have := coefficient_bound (l := l) (q := q) (h := h) hgb hJ hf0 hf hX0 hX hh hq hm
      rwa [logZDeriv, e] at this
  simpa only [logZDeriv, e] using key

end TaylorSeries

open TaylorSeries

/-- **Lemma 9.5, Taylor series at zero source** (`l.src.series`, line 2836). -/
theorem taylorSeriesAtZero : Phi44Eps.TaylorSeriesAtZero.Stmt := by
  intro ε hε g lam R hgb hR _ μ f hf0 hfs hX
  have hJ : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R)) := by
    have h := Sources.isInteractionKernel_cut hε lam (ENNReal.ofReal_pos.2 hR)
    rwa [show cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R by simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]] at h
  obtain ⟨H, hE, hV⟩ := freeStateCumulantSigns g (-lam) _ hgb hJ
  have hf : ∀ x, x ∉ hfs.toFinset → f x = 0 := fun x hx => by simpa using hx
  have hsign {ι : Type} [Fintype ι] [DecidableEq ι] (he : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι) (x : ι → Site) : 0 ≤ signedCumulant μ x := hV ι x he h0
  have hX0 : 0 ≤ -logZDeriv μ (fun _ : Fin 4 => f) := by
    have h : 0 ≤ (-1 : ℝ) ^ (Fintype.card (Fin 4) / 2 - 1) * logZDeriv μ (fun _ : Fin 4 => f) :=
      (abs_nonneg _).trans (abs_logZDeriv_le (ι := Fin 4) hE (hsign (by decide) (by decide)) hf fun _ x => (abs_of_nonneg (hf0 x)).le)
    rwa [show (-1 : ℝ) ^ (Fintype.card (Fin 4) / 2 - 1) = -1 by norm_num, neg_one_mul] at h
  refine ⟨hX0, fun n hn => ?_, fun l h q hl hhq => ?_⟩
  · refine (tsum_signedCumulant_eq hE hf).trans_le ?_
    rw [Fintype.card_fin, Nat.mul_div_cancel_left n two_pos]
    exact pairing_leeYang hgb hJ H hf0 hf hn
  have hsum (x : Site) : 0 ≤ ∑ i, |q i x| := sum_nonneg fun _ _ => abs_nonneg _
  have hh (x : Site) : |h x| ≤ f x := (le_add_of_nonneg_right (hsum x)).trans (hhq x)
  have hq (i : Fin l) (x : Site) : |q i x| ≤ f x :=
    (single_le_sum (f := fun i => |q i x|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hhq x))
  have hhs : (Function.support h).Finite := hfs.subset fun x hx hx' => hx (abs_nonpos_iff.1 ((hh x).trans_eq hx'))
  obtain ⟨-, hHh, htilt⟩ := freeStateFiniteSource g (-lam) _ hgb.1 hgb.2 hJ.1 hJ.2.1 hJ.2.2 h hhs
  refine ⟨hHh, ?_⟩
  have key := hasSum_all_orders hgb hJ hf0 hf hX0 hX hl hh hq
  rw [← htilt] at key
  have hinj : Function.Injective fun n : {n : ℕ // 1 ≤ n ∧ l ≤ 2 * n} => 2 * n.1 - l := fun a b hab => Subtype.ext (by
    have h1 := a.2.2
    have h2 := b.2.2
    simp only at hab
    omega)
  refine ((hinj.hasSum_iff fun m hm => ?_).2 key).congr_fun fun n => ?_
  · have ho : Odd (Fintype.card (Fin l ⊕ Fin m)) := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      by_contra he
      obtain ⟨n, hn⟩ := (Nat.not_odd_iff_even.1 he).two_dvd
      exact hm ⟨⟨n, by omega, by omega⟩, by simp only; omega⟩
    rw [logZDeriv_eq_zero_of_odd (s := hfs.toFinset) hgb.1 H ?_ ho, zero_div]
    rintro (i | i) x hx
    · exact abs_nonpos_iff.1 ((hq i x).trans_eq (hf x hx))
    · exact abs_nonpos_iff.1 ((hh x).trans_eq (hf x hx))
  · rw [Function.comp_apply, div_eq_inv_mul]
    rfl

end Phi44Eps.Proofs
