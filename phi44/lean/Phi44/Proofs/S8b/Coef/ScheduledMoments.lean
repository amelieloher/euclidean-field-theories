module

public import Phi44.Proofs.S8b.Coef.LiftedPowerDrop
public import Phi44.Proofs.S8b.Coef.FinitePart
import Phi44.Proofs.S8b.Coef.FiniteBlockMoment
import Phi44.Proofs.S8b.Coef.BlockAverage
import Phi44.Proofs.S8b.Coef.LatticeReverse
import Phi44.Proofs.S8b.Coef.LiftedCovariance
import Phi44.Proofs.S8b.Coef.MomentComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the two normalized fine moments

The localized power-drop comparison can be summed against each
displacement weight. It compares the finite and massless fine moments
uniformly, including the missing lattice tail (paper line 2168).
-/

open Filter Finset Real
open scoped Topology

namespace Phi44.Proofs

private theorem coef_torus_add_lift {N : ℕ} [NeZero N] (x : Site) (z : TorusSite N) :
    coef_reduce N (x + torusLift z) = coef_reduce N x + z := by
  funext i
  simp only [coef_reduce, Pi.add_apply, Int.cast_add, torusLift, ZMod.coe_valMinAbs]

/-- At the scheduled mass, each normalized weighted torus drop differs
from its massless block average by the ratio of the two scales. -/
public theorem coef_scheduled_fine_moment
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt)
    (hg : GaussianReference.onZ4.Stmt) (hgt : GaussianReference.Stmt) (hd : ReferenceKernels.massDerivative.Stmt)
    (hr : ReferenceChain.Stmt) (hl : ReferenceChain.onZ4.Stmt) (hc : ReferenceChain.compose.Stmt)
    (hk : StepKernels.Stmt) (hkl : StepKernels.onZ4.Stmt) (p : ℕ) (hp : p ≤ 1) :
    ∀ᶠ _ρ in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∃ C > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] {θ : ℝ}, IsDepthRatio b θ Q → θ ≤ 1 →
        ∀ (s : Stop b θ M) (m : ℕ), m < s.n → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      let N := levelSide Q b M (m + 1)
      let S := b ^ (m + 1 - 0) * N
      |(S : ℝ)⁻¹ ^ 4 * (∑ x : TorusSite S, ∑ z : TorusSite S, (firstCoordSq z) ^ p *
        stepDecrease b m N ν (s.sched m) (p + 2) (x + z) x) - coef_stepMoment b m ν p| ≤
        C * ((b : ℝ) ^ m / (b : ℝ) ^ s.n) := by
  filter_upwards [coef_scheduled_power_drop hs hv hg hgt hd hr hl hc hk hkl] with ρ hpow
  intro b _ hb ho
  obtain ⟨a₁, ha₁, A, hA, hpow⟩ := hpow b hb ho
  obtain ⟨a₀, ha₀, B, hB, hlat⟩ := hkl b hb ho
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  let a := min a₁ (a₀ / b)
  have ha : 0 < a := lt_min ha₁ (div_pos ha₀ hb₀)
  obtain ⟨V, hV, hcompare⟩ := coef_shortest_moment_comparison ha (2 * p)
  refine ⟨V * (A + B * (8 / a)), by positivity, ?_⟩
  intro Q M _ θ hQ hθ s m hm ν hν N S
  let L := (b : ℝ) ^ m
  let r := L / (b : ℝ) ^ s.n
  let k := p + 2
  have hk₂ : k = 2 ∨ k = 3 := by dsimp [k]; omega
  have hkM : k ∈ ({1, 2, 3} : Finset ℕ) := by rcases hk₂ with he | he <;> simp [he]
  have hL : 0 < L := by dsimp [L]; positivity
  have hL₁ : 1 ≤ L := one_le_pow₀ hb₁
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hz : (0 : ℝ) ∈ Set.Icc 0 ((b : ℝ) ^ 2)⁻¹ := ⟨le_rfl, by positivity⟩
  have hP : (S : ℝ) / L = ((b * N : ℕ) : ℝ) := by
    have H : (S : ℝ) = L * ((b * N : ℕ) : ℝ) := by
      dsimp only [S, L]
      simp only [Nat.sub_zero, Nat.cast_mul, Nat.cast_pow, pow_succ]
      ring
    rw [H, mul_comm, mul_div_cancel_right₀ _ hL.ne']
  have hside : b * N = levelSide Q b M m := coef_levelSide_succ (hm.trans_le s.n_le)
  have hsize : 1 ≤ s.sched m * ((b * N : ℕ) : ℝ) ^ 2 := by
    rw [hside]
    exact s.one_le_sched_mul_sq hQ ((hm.trans_le s.n_le).le)
  have hNr : ((b * N : ℕ) : ℝ)⁻¹ ≤ r := by
    refine le_trans ?_ (coef_stop_sqrt_sched s hθ m)
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (s.sched_pos m).le, inv_pow, ← one_div]
    exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos (b * N))) 2)).mpr hsize
  have htail : exp (-(a / 8) * ((S : ℝ) / L)) ≤ (8 / a) * r := by
    rw [hP]
    let W := (a / 8) * ((b * N : ℕ) : ℝ)
    have hW : 0 < W := mul_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos (b * N)))
    have hWE : W ≤ exp W := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp W)
    rw [show -(a / 8) * ((b * N : ℕ) : ℝ) = -W by dsimp [W]; ring]
    rw [exp_neg]
    refine (inv_anti₀ hW hWE).trans ?_
    have he : W⁻¹ = (8 / a) * ((b * N : ℕ) : ℝ)⁻¹ := by dsimp only [W]; field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left hNr (by positivity)
  let F (u : TorusSite S) := ∑ z : TorusSite S, (firstCoordSq z) ^ p *
    stepDecrease b m N ν (s.sched m) k (u + z) u
  let G (x : Site) := ∑' z : Site, (z 0 : ℝ) ^ (2 * p) * stepDecreaseZ4 b m ν 0 k x (x + z)
  have hloc (x : Site) : |F (coef_reduce S x) - G x| ≤ V * (A + B * (8 / a)) * r := by
    let T (z : TorusSite S) := stepDecrease b m N ν (s.sched m) k (coef_reduce S x + z) (coef_reduce S x)
    let K (z : Site) := stepDecreaseZ4 b m ν 0 k (x + z) x
    have hK (z : Site) : |K z| ≤ B * (L ^ (2 * k))⁻¹ * exp (-a * (siteNorm z / L)) := by
      have H := (hlat m ν hν 0 hz).2.2.2.2 k hkM (x + z) x
      simp only [add_sub_cancel_left] at H
      refine H.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
      rw [pow_succ]
      change -a₀ * siteNorm z / (L * b) ≤ -a * (siteNorm z / L)
      rw [show -a₀ * siteNorm z / (L * b) = -(a₀ / b) * (siteNorm z / L) by ring]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (div_nonneg (sqrt_nonneg _) hL.le)
    have hdiff (z : TorusSite S) :
        |T z - K (torusLift z)| ≤ A * (L ^ (2 * k))⁻¹ * r *
          exp (-a * (siteNorm (torusLift z) / L)) := by
      have H := hpow Q M hQ hθ s m hm ν hν x z k hk₂
      rw [coef_torus_add_lift] at H
      exact H.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left _ _)) (div_nonneg (sqrt_nonneg _) hL.le))) (by positivity))
    have h := hcompare S L (B * (L ^ (2 * k))⁻¹) (A * (L ^ (2 * k))⁻¹ * r)
      hL₁ (by positivity) (by positivity) T K hK hdiff
    have he : F (coef_reduce S x) = ∑ z : TorusSite S, ((torusLift z) 0 : ℝ) ^ (2 * p) * T z := by
      apply sum_congr rfl
      intro z _
      rw [pow_mul]
      rfl
    have hf : G x = ∑' z : Site, (z 0 : ℝ) ^ (2 * p) * K z := by
      apply tsum_congr
      intro z
      rw [coef_stepDecreaseZ4_symm b m ν 0 k x (x + z)]
    rw [he, hf]
    have H := mul_le_mul_of_nonneg_left htail (show 0 ≤ B * (L ^ (2 * k))⁻¹ by positivity)
    have H' := add_le_add (le_refl (A * (L ^ (2 * k))⁻¹ * r)) H
    refine h.trans ((mul_le_mul_of_nonneg_left H' (show 0 ≤ V * L ^ (2 * p + 4) by positivity)).trans_eq ?_)
    have hkE : 2 * p + 4 = 2 * k := by dsimp [k]; omega
    rw [hkE]
    field_simp
  have hGshift (x w : Site) : G (x + (↑(b ^ (m + 1)) : ℤ) • w) = G x :=
    coef_stepMoment_periodic b m ν k (2 * p) x w
  have h := coef_finite_block_moment (R := N) (L := b ^ (m + 1))
    (F := fun u => F (siteCast (by simp [S, mul_comm]) u)) G _ hGshift
    (fun x => by rw [coef_reduce_siteCast]; exact hloc x)
  have hS : N * b ^ (m + 1) = S := by simp [S, mul_comm]
  have he : (∑ u : TorusSite (N * b ^ (m + 1)), F (siteCast hS u)) = ∑ u, F u :=
    Fintype.sum_equiv (siteCast hS) _ _ fun _ => rfl
  rw [he] at h
  simpa only [hS, F, G, k, coef_stepMoment] using h

end Phi44.Proofs
