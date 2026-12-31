module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Proofs.S8b.Coef.ShortestLift
import Phi44.Proofs.S7.RefZ4Limit.Periodize
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ring

/-!
# Unfolding the two conditional means in a torus contraction

A torus sandwich of two periodized rows is a lattice sum with the middle
kernel evaluated at the two residues. This is the periodization step in
paper line 2166.
-/

open Finset MeasureTheory
open scoped Matrix

namespace Phi44.Proofs

/-- Adding an integer period to a canonical lift leaves its residue
unchanged. -/
public theorem coef_reduce_lift_period {N : ℕ} [NeZero N] (x : TorusSite N) (v : Site) :
    coef_reduce N (torusLift x + (N : ℤ) • v) = x := by
  funext i
  change (((torusLift x + (N : ℤ) • v) i : ℤ) : ZMod N) = x i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, torusLift, ZMod.coe_valMinAbs]

private theorem coef_periodized_row_pairing {N : ℕ} [NeZero N]
    (F : Site → ℝ) (Fₜ W : TorusSite N → ℝ)
    (hFₜ : ∀ a, HasSum (fun v : Site => F (torusLift a + (N : ℤ) • v)) (Fₜ a)) :
    HasSum (fun u : Site => F u * W (coef_reduce N u)) (∑ a, Fₜ a * W a) := by
  let G (u : Site) := F u * W (coef_reduce N u)
  have hGₐ (a : TorusSite N) : HasSum (fun v : Site => G (torusLift a + (N : ℤ) • v))
      (Fₜ a * W a) := by
    simpa only [G, coef_reduce_lift_period] using (hFₜ a).mul_right (W a)
  have hG : Summable G := refZ4_summable_of_cosets (M := N) G fun a => (hGₐ a).summable
  refine hG.hasSum_iff.mpr ?_
  rw [← refZ4_tsum_tile (M := N) G hG]
  exact sum_congr rfl fun a _ => (hGₐ a).tsum_eq

/-- Unfolding two periodized rows keeps the middle matrix periodic and yields
an absolutely convergent sum over both lattice variables. -/
public theorem coef_periodized_sandwich {N : ℕ} [NeZero N]
    (F G : Site → ℝ) (Fₜ Gₜ : TorusSite N → ℝ) (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hF : Summable F) (hG : Summable G)
    (hFₜ : ∀ a, HasSum (fun v : Site => F (torusLift a + (N : ℤ) • v)) (Fₜ a))
    (hGₜ : ∀ a, HasSum (fun v : Site => G (torusLift a + (N : ℤ) • v)) (Gₜ a)) :
    HasSum (fun uv : Site × Site =>
      F uv.1 * A (coef_reduce N uv.1) (coef_reduce N uv.2) * G uv.2)
      (∑ a, ∑ b, Fₜ a * A a b * Gₜ b) := by
  let f (uv : Site × Site) := F uv.1 * A (coef_reduce N uv.1) (coef_reduce N uv.2) * G uv.2
  let B := ∑ a, ∑ b, |A a b|
  have hB (a b : TorusSite N) : |A a b| ≤ B :=
    (single_le_sum (f := fun b => |A a b|) (fun _ _ => abs_nonneg _) (mem_univ b)).trans
      (single_le_sum (f := fun a => ∑ b, |A a b|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a))
  have hs : Summable f := by
    have hh := hF.abs.mul_of_nonneg hG.abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    refine (hh.mul_left B).of_norm_bounded fun uv => ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB _ _) (abs_nonneg _))
      (abs_nonneg _)).trans_eq (by ring)
  refine hs.hasSum_iff.mpr ?_
  rw [Summable.tsum_prod hs]
  let W (a : TorusSite N) := ∑ b, Gₜ b * A a b
  have he (u : Site) : ∑' v, f (u, v) = F u * W (coef_reduce N u) := by
    have hh := (coef_periodized_row_pairing G Gₜ (A (coef_reduce N u)) hGₜ).mul_left (F u)
    refine (hh.congr_fun fun v => ?_).tsum_eq
    dsimp only [f]
    ring
  simp only [he]
  refine (coef_periodized_row_pairing F Fₜ W hFₜ).tsum_eq.trans ?_
  apply sum_congr rfl
  intro a _
  simp only [W, mul_sum]
  exact sum_congr rfl fun b _ => by ring

/-- Shifting a conditional mean in both coordinates by the same coarse
translation leaves its entry unchanged. -/
public theorem coef_condMeanZ4_shift (b : ℕ) [NeZero b] (i m : ℕ)
    (ν t : ℝ) (x y v : Site) :
    condMeanZ4 b i m ν t (x + (↑(b ^ (m - i)) : ℤ) • v) (y + v) =
      condMeanZ4 b i m ν t x y := by
  unfold condMeanZ4
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  refine sum_congr rfl fun k _ => ?_
  congr 2
  exact sum_congr rfl fun j _ => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

/-- The torus conditional mean also periodizes in the coarse variable. -/
public theorem coef_condMean_row_periodize (h : ReferenceZ4.limit.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (i m : ℕ) (hi : i ≤ m) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x : TorusSite (b ^ (m - i) * N)) (y : TorusSite N) :
    HasSum (fun v : Site => condMeanZ4 b i m ν t (torusLift x) (torusLift y + (N : ℤ) • v))
      (condMean b i m N ν t x y) := by
  have H := ((h b hb ho m ν hν).2.1 N hN t ht).2.2.2.2 i hi x y
  refine ((Equiv.neg Site).hasSum_iff.mpr H).congr_fun fun v => ?_
  symm
  change condMeanZ4 b i m ν t (torusLift x + ((b ^ (m - i) * N : ℕ) : ℤ) • (-v)) (torusLift y) = _
  rw [Nat.cast_mul, ← smul_smul, smul_neg,
    show torusLift y = (torusLift y + (N : ℤ) • v) + -((N : ℤ) • v) by abel,
    coef_condMeanZ4_shift]
  congr 1
  abel

/-- A representative of the fine site can be chosen freely in the row
periodization. Its coarse period shift is absorbed in the index of the
periodization sum. -/
public theorem coef_condMean_row_periodize_lift (h : ReferenceZ4.limit.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (i m : ℕ) (hi : i ≤ m) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x : Site) (y : TorusSite N) :
    HasSum (fun v : Site => condMeanZ4 b i m ν t x (torusLift y + (N : ℤ) • v))
      (condMean b i m N ν t (coef_reduce (b ^ (m - i) * N) x) y) := by
  let L := b ^ (m - i)
  let r := coef_reduce (L * N) x
  have hdvd (i : Fin 4) : ((L * N : ℕ) : ℤ) ∣ x i - torusLift r i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    change r i - (torusLift r i : ZMod (L * N)) = 0
    simp [torusLift]
  let w : Site := fun i => (x i - torusLift r i) / ((L * N : ℕ) : ℤ)
  have he : x = torusLift r + (L : ℤ) • ((N : ℤ) • w) := by
    have hh : ((L * N : ℕ) : ℤ) • w = x - torusLift r := by
      funext i
      exact Int.mul_ediv_cancel' (hdvd i)
    rw [Nat.cast_mul, mul_smul] at hh
    rw [hh]
    abel
  have hrow := coef_condMean_row_periodize h hb ho hN i m hi hν ht r y
  have heq (v : Site) : condMeanZ4 b i m ν t x (torusLift y + (N : ℤ) • v) =
      condMeanZ4 b i m ν t (torusLift r) (torusLift y + (N : ℤ) • (v - w)) := by
    have hz : torusLift y + (N : ℤ) • v =
        (torusLift y + (N : ℤ) • (v - w)) + (N : ℤ) • w := by
      rw [add_assoc, ← smul_add, sub_add_cancel]
    conv_lhs => rw [he, hz, coef_condMeanZ4_shift]
  have hcomp : (fun v : Site => condMeanZ4 b i m ν t x (torusLift y + (N : ℤ) • v)) =
      (fun v : Site => condMeanZ4 b i m ν t (torusLift r) (torusLift y + (N : ℤ) • v)) ∘
        Equiv.subRight w := funext heq
  rw [hcomp]
  exact (Equiv.subRight w).hasSum_iff.mpr hrow

end Phi44.Proofs
