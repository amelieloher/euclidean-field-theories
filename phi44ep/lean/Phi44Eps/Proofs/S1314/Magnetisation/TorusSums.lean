module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Phi44Eps.Proofs.S1314.LeeYang.Proof
import Phi44Eps.Proofs.S1314.LeeYang.Volumes
import Phi44Eps.Proofs.S1314.UniformField.TorusMatrix
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S7.FiniteFlow.Proof
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The mean in a uniform field on a torus, up to the sixth cumulant

Paper `paper/phi44eps.tex`, lines 4683–4689. For `a ≥ 0` one has `1 - a ≤ (1+a)⁻¹ ≤ 1 - a + a²`. With `a = u_j h²` in e.magn.LY this bounds the mean by the sums of `u_j²` and `u_j³`, which are the
cumulants of the sum of the spins (e.ferro.LYcum). By translation invariance such a cumulant, divided by the number of sites, is a sum over the families of sites that begin at the origin.

* `leeYang_mean_bounds`: the bounds for the sequence `u`.
* `cumulant_total`: the cumulant of the sum of the spins.
* `torus_mean_bounds`: `h(χ - h²V₄/6) ≤ m ≤ h(χ - h²V₄/6 + h⁴V₆/120)` on the torus, where `V_{2n}` is the sum of `V_n(0,x₂,…,x_{2n})`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.CutMagnetisation

/-- `1 - a ≤ (1+a)⁻¹ ≤ 1 - a + a²` in the sum e.magn.LY. -/
private theorem leeYang_mean_bounds {v : ℝ} {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (hs : Summable u) (h : ℝ) :
    (v + 2 * ∑' j, u j) - 2 * h ^ 2 * ∑' j, u j ^ 2 ≤ v + ∑' j, 2 * u j / (1 + u j * h ^ 2) ∧
      v + ∑' j, 2 * u j / (1 + u j * h ^ 2) ≤ (v + 2 * ∑' j, u j) - 2 * h ^ 2 * ∑' j, u j ^ 2 + 2 * h ^ 4 * ∑' j, u j ^ 3 := by
  have hle (j : ℕ) : u j ≤ ∑' j, u j := hs.le_tsum j fun i _ => hu i
  have h2 : Summable fun j => u j ^ 2 := by
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) (hs.mul_left (∑' j, u j))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hle j) (hu j)
  have h3 : Summable fun j => u j ^ 3 := by
    refine Summable.of_nonneg_of_le (fun j => pow_nonneg (hu j) 3) (fun j => ?_) (h2.mul_left (∑' j, u j))
    rw [pow_succ' (u j) 2]
    exact mul_le_mul_of_nonneg_right (hle j) (sq_nonneg _)
  have hpos (j : ℕ) : 0 < 1 + u j * h ^ 2 := by have := mul_nonneg (hu j) (sq_nonneg h); linarith
  have hq : Summable fun j => 2 * u j / (1 + u j * h ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (mul_nonneg zero_le_two (hu j)) (hpos j).le) (fun j => ?_) (hs.mul_left 2)
    exact div_le_self (mul_nonneg zero_le_two (hu j)) (le_add_of_nonneg_right (mul_nonneg (hu j) (sq_nonneg h)))
  have hl := (hs.mul_left 2).sub (h2.mul_left (2 * h ^ 2))
  have hr := hl.add (h3.mul_left (2 * h ^ 4))
  have e1 : ∑' j, (2 * u j - 2 * h ^ 2 * u j ^ 2) = 2 * ∑' j, u j - 2 * h ^ 2 * ∑' j, u j ^ 2 := by
    rw [(hs.mul_left 2).tsum_sub (h2.mul_left _), tsum_mul_left, tsum_mul_left]
  have e2 : ∑' j, (2 * u j - 2 * h ^ 2 * u j ^ 2 + 2 * h ^ 4 * u j ^ 3) = 2 * ∑' j, u j - 2 * h ^ 2 * ∑' j, u j ^ 2 + 2 * h ^ 4 * ∑' j, u j ^ 3 := by
    rw [hl.tsum_add (h3.mul_left _), e1, tsum_mul_left]
  have b1 : ∑' j, (2 * u j - 2 * h ^ 2 * u j ^ 2) ≤ ∑' j, 2 * u j / (1 + u j * h ^ 2) := by
    refine hl.tsum_le_tsum (fun j => ?_) hq
    rw [le_div_iff₀ (hpos j)]
    have : 0 ≤ 2 * h ^ 4 * u j ^ 3 := mul_nonneg (by positivity) (pow_nonneg (hu j) 3)
    linear_combination this
  have b2 : ∑' j, 2 * u j / (1 + u j * h ^ 2) ≤ ∑' j, (2 * u j - 2 * h ^ 2 * u j ^ 2 + 2 * h ^ 4 * u j ^ 3) := by
    refine hq.tsum_le_tsum (fun j => ?_) hr
    rw [div_le_iff₀ (hpos j)]
    have : 0 ≤ 2 * h ^ 6 * u j ^ 4 := by positivity
    linear_combination this
  rw [e1] at b1
  rw [e2] at b2
  constructor <;> linarith only [b1, b2]

/-- A sum of a translation invariant function over families is the number of sites times the sum over the families that begin at the origin. -/
private theorem sum_eq_card_mul {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {m : ℕ} (hm : 0 < m) {f : (Fin m → T) → ℝ}
    (hf : ∀ x a, f (fun i => x i + a) = f x) : ∑ x, f x = Fintype.card T * ∑ x : PinnedFamily T m, f x.1 := by
  let e : T × PinnedFamily T m ≃ (Fin m → T) :=
    { toFun := fun p i => p.2.1 i + p.1
      invFun := fun x => (x ⟨0, hm⟩, ⟨fun i => x i - x ⟨0, hm⟩, fun i hi => by
        obtain rfl : i = ⟨0, hm⟩ := Fin.ext hi
        exact sub_self _⟩)
      left_inv := fun p => by
        have h0 : p.2.1 ⟨0, hm⟩ = 0 := p.2.2 _ rfl
        refine Prod.ext (by simp only [h0, zero_add]) (Subtype.ext (funext fun i => ?_))
        simp only [h0, zero_add, add_sub_cancel_right]
      right_inv := fun x => by
        funext i
        simp only [sub_add_cancel] }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have h (a : T) (x : PinnedFamily T m) : f (e (a, x)) = f x.1 := hf x.1 a
  simp only [h, sum_const, card_univ, nsmul_eq_mul]

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

private theorem card_torus : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [ZMod.card]

/-- The cumulant of the sum of the spins on the torus. -/
private theorem cumulant_total (hg : 0 < g) {m : ℕ} (hm : 0 < m) :
    (-1 : ℝ) ^ (m / 2 - 1) * jointCumulant (torusCutLawTop N ε g lam R 0) (fun (_ : Fin m) φ => ∑ x, φ x) =
      (N : ℝ) ^ 3 * ∑ x : PinnedFamily (TorusSite N) m, signedCumulant (torusCutLawTop N ε g lam R 0) x.1 := by
  have hF : IsFiniteMeasure (torusCutLawTop N ε g lam R 0) := ferroLaw_isFiniteMeasure _ _ _ _
  have h1 := (jointCumulantMultilinear (TorusField N) (torusCutLawTop N ε g lam R 0) (Fin m) (TorusSite N) (fun _ _ => 1) (fun _ x φ => φ x)
    fun c => FiniteFlow.hasJointMoments_ferroLaw hg _ _ _ c).2
  simp only [one_mul, prod_const_one] at h1
  have h2 (x : Fin m → TorusSite N) (a : TorusSite N) :
      signedCumulant (torusCutLawTop N ε g lam R 0) (fun i => x i + a) = signedCumulant (torusCutLawTop N ε g lam R 0) x := by
    have h := FreeLaws.signedCumulant_map (torusCutLawTop N ε g lam R 0) (fun z : TorusSite N => z + a) x
    have hi : (torusCutLawTop N ε g lam R 0).map (fun φ z => φ (z + a)) = torusCutLawTop N ε g lam R 0 :=
      freeStateInvariant.2 N ε g lam (torusCutKernelTop N ε R) 0 a
    rw [hi] at h
    exact h.symm
  rw [h1, ← card_torus, ← sum_eq_card_mul hm h2, mul_sum]
  exact sum_congr rfl fun x _ => by rw [signedCumulant, Fintype.card_fin]

/-- The mean on the torus in the uniform field `h ≥ 0`, up to the sixth cumulant (lines 4683–4689). -/
theorem torus_mean_bounds (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {h : ℝ} (hh : 0 ≤ h) :
    let μ := torusCutLawTop N ε g lam R 0
    let V := fun n : ℕ => ∑ x : PinnedFamily (TorusSite N) (2 * n), signedCumulant μ x.1
    h * (∑ x, twoPoint μ x - h ^ 2 * V 2 / 6) ≤ fieldMean (torusCutLawTop N ε g lam R fun _ => h) 0 ∧
      fieldMean (torusCutLawTop N ε g lam R fun _ => h) 0 ≤ h * (∑ x, twoPoint μ x - h ^ 2 * V 2 / 6 + h ^ 4 * V 3 / 120) := by
  intro μ V
  have hF := UniformField.isFerromagnetic_torusCutInteraction (N := N) hε lam hR
  obtain ⟨v, u, -, hu, hs, hvar, hcum, hmean⟩ := uniformFieldLeeYang (TorusSite N) g (-lam) _ hgb hF
  have hN : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 3
  have hχ : v + 2 * ∑' j, u j = (N : ℝ) ^ 3 * ∑ x, twoPoint μ x := by
    rw [hvar]
    have e (x : TorusSite N) : ∑ y, pairMoment μ x y = ∑ y, twoPoint μ y := by
      simp only [μ, FiniteSet.torus_pairMoment_eq]
      exact (Equiv.subRight x).sum_comp fun v => twoPoint (torusCutLawTop N ε g lam R 0) v
    calc _ = ∑ x, ∑ y, pairMoment μ x y := rfl
      _ = _ := by simp only [e, sum_const, card_univ, nsmul_eq_mul, card_torus]
  have h4 : 2 * ∑' j, u j ^ 2 = (N : ℝ) ^ 3 * V 2 / 6 := by
    have h1 := hcum 2 le_rfl
    have h2 := cumulant_total (N := N) (ε := ε) (lam := lam) (R := R) hgb.1 (m := 2 * 2) (by norm_num)
    norm_num [Nat.factorial] at h1 h2
    have e : (N : ℝ) ^ 3 * V 2 = -jointCumulant (torusCutLawTop N ε g lam R 0) (fun (_ : Fin 4) φ => ∑ x, φ x) := h2.symm
    have h1' : (∑' j, u j ^ 2) / 2 = -jointCumulant (torusCutLawTop N ε g lam R 0) (fun (_ : Fin 4) φ => ∑ x, φ x) / 24 := h1
    rw [e]
    linarith only [h1']
  have h6 : 2 * ∑' j, u j ^ 3 = (N : ℝ) ^ 3 * V 3 / 120 := by
    have h1 := hcum 3 (by norm_num)
    have h2 := cumulant_total (N := N) (ε := ε) (lam := lam) (R := R) hgb.1 (m := 2 * 3) (by norm_num)
    norm_num [Nat.factorial] at h1 h2
    have e : (N : ℝ) ^ 3 * V 3 = jointCumulant (torusCutLawTop N ε g lam R 0) (fun (_ : Fin 6) φ => ∑ x, φ x) := h2.symm
    have h1' : (∑' j, u j ^ 3) / 3 = jointCumulant (torusCutLawTop N ε g lam R 0) (fun (_ : Fin 6) φ => ∑ x, φ x) / 720 := h1
    rw [e]
    linarith only [h1']
  have hm : (N : ℝ) ^ 3 * fieldMean (torusCutLawTop N ε g lam R fun _ => h) 0 = h * (v + ∑' j, 2 * u j / (1 + u j * h ^ 2)) := by
    have h1 := UniformLeeYang.sum_torus_mean N ε g lam (torusCutKernelTop N ε R) h
    have h2 : ∑ x, fieldMean (torusLaw N ε g lam (torusCutKernelTop N ε R) fun _ => h) x = h * (v + ∑' j, 2 * u j / (1 + u j * h ^ 2)) := (hmean h).1
    rw [← h2]
    change _ * fieldMean (torusLaw N ε g lam (torusCutKernelTop N ε R) fun _ => h) 0 = _
    rw [← h1, mul_inv_cancel_left₀ hN.ne']
  obtain ⟨b1, b2⟩ := leeYang_mean_bounds (v := v) hu hs h
  rw [hχ] at b1 b2
  constructor
  · refine le_of_mul_le_mul_left ?_ hN
    rw [hm]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b1 hh)
    linear_combination h ^ 3 * h4
  · refine le_of_mul_le_mul_left ?_ hN
    rw [hm]
    refine (mul_le_mul_of_nonneg_left b2 hh).trans (le_of_eq ?_)
    linear_combination -h ^ 3 * h4 + h ^ 5 * h6

end Phi44Eps.Proofs.CutMagnetisation
