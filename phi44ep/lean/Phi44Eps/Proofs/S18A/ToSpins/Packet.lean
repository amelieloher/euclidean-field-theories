module

public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.PacketWave.Targets
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The wave packet is a smoothed function

Paper `paper/phi44eps.tex`, line 7987. The target is `packetIsSmooth`. On the torus let `p` be the image of the periodisation `v` of `v_L` under the operator `e^{r²(-Δ)/2}`, `r = cL`. Then `K_r^{1/2} p = v`. The Fourier
transform of `v` vanishes at the momenta `q` with `|q| > 1.1/L`, and `r² ω₀(q)/2 ≤ r² |q|²/2 ≤ c²` at the others, so `|p| ≤ e^{c²} |v|`. The norm of `v` tends to `|v_L| = 1` by dominated convergence.
-/

public section

open Filter
open scoped Matrix Topology

namespace Phi44Eps.Proofs

namespace ToSpins

/-! ### The inverse of the smoothing -/

section Torus

variable {N : ℕ} [NeZero N]

/-- The symbol of `-Δ` is at most `|p|²`. -/
private theorem lapSymbol_le (p : Space) : lapSymbol p ≤ ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, lapSymbol, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := p i)]

/-- The symbol of `-Δ` at the momentum `2πk/N` may be computed with the representative of `k` in the cube. -/
private theorem lapSymbol_rep (k : TorusSite N) : lapSymbol (torusMomentum k) = lapSymbol ((2 * Real.pi / (N : ℝ)) • siteToSpace (torusRep k)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  simp only [lapSymbol]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (torusRep k i) - ((k i).val : ℤ) = N * m := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp ?_
    have := congrFun (torusProj_torusRep k) i
    simp only [torusProj] at this
    simp [this]
  have h1 : ((torusRep k i : ℤ) : ℝ) = ((k i).val : ℝ) + N * m := by
    have := congrArg (Int.cast : ℤ → ℝ) hm
    push_cast at this
    linarith
  have h2 : ((2 * Real.pi / (N : ℝ)) • siteToSpace (torusRep k)) i = torusMomentum k i + m * (2 * Real.pi) := by
    simp only [torusMomentum, siteToSpace, PiLp.smul_apply, smul_eq_mul, h1]
    field_simp
  rw [h2, Real.cos_add_int_mul_two_pi]

/-- If the Fourier transform of `v` vanishes where `r² ω₀ / 2 > a`, then `v = K_r^{1/2} p` with `|p|² ≤ e^{2a} |v|²`. -/
private theorem exists_unsmoothed (r a : ℝ) (v : TorusField N) (hv : ∀ k : TorusSite N, Phi44Eps.torusFourier v k ≠ 0 → r ^ 2 / 2 * lapSymbol (torusMomentum k) ≤ a) :
    ∃ p : TorusField N, halfSmoothMatrix N r *ᵥ p = v ∧ sqNorm p ≤ Real.exp (2 * a) * sqNorm v := by
  obtain ⟨-, hnorm, hconv, -, -, -, -, -⟩ := torusFourier N
  obtain ⟨hinv, -⟩ := torusFourier N
  let F : ℝ → ℝ := fun s => Real.exp (r ^ 2 / 2 * s)
  let p : TorusField N := fun x => ∑ y, torusLaplaceKernel N F (x - y) * v y
  have hp (k : TorusSite N) : Phi44Eps.torusFourier p k = (F (lapSymbol (torusMomentum k)) : ℂ) * Phi44Eps.torusFourier v k := hconv F v k
  refine ⟨p, ?_, ?_⟩
  · have h1 (k : TorusSite N) : Phi44Eps.torusFourier (halfSmoothMatrix N r *ᵥ p) k = Phi44Eps.torusFourier v k := by
      have h2 := hconv (fun s => Real.exp (-(r ^ 2 / 2) * s)) p k
      refine h2.trans ?_
      rw [hp, ← mul_assoc, ← Complex.ofReal_mul]
      simp only [F]
      rw [← Real.exp_add]
      simp
    funext x
    apply Complex.ofReal_injective
    rw [hinv _ x, hinv v x]
    simp_rw [h1]
  · simp only [sqNorm]
    have h3 : (0 : ℝ) ≤ (N : ℝ)⁻¹ ^ 3 := by positivity
    rw [hnorm p, hnorm v, mul_left_comm, Finset.mul_sum _ _ (Real.exp (2 * a))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) h3
    rw [hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rcases eq_or_ne (Phi44Eps.torusFourier v k) 0 with h | h
    · simp [h]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simp only [F]
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith [hv k h]

/-- `v_L = K_{cL}^{1/2} p` on the torus. -/
private theorem exists_packet {c : ℝ} (ψ : PacketProfile) {L : ℝ} (hL : 1 ≤ L) : ∃ p : TorusField N, halfSmoothMatrix N (c * L) *ᵥ p = periodize N (packetWave ψ L) ∧
    sqNorm p ≤ Real.exp (2 * c ^ 2) * sqNorm (periodize N (packetWave ψ L)) := by
  have hL0 : 0 < L := by linarith
  refine exists_unsmoothed (c * L) (c ^ 2) _ fun k hk => ?_
  rw [(packetWaveFourier ψ L hL).2.2 N k] at hk
  set q : Space := (2 * Real.pi / (N : ℝ)) • siteToSpace (torusRep k) with hq
  have h1 : ψ.toFun (L • q) ≠ 0 := fun h => hk (by rw [h, mul_zero, Complex.ofReal_zero])
  have h2 : ‖L • q‖ ≤ 1.1 := (ψ.support_subset h1).2
  have h3 : ‖L • q‖ ^ 2 ≤ 1.1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h3
  rw [lapSymbol_rep, ← hq]
  have h4 := lapSymbol_le q
  calc (c * L) ^ 2 / 2 * lapSymbol q ≤ (c * L) ^ 2 / 2 * ‖q‖ ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = c ^ 2 / 2 * (L ^ 2 * ‖q‖ ^ 2) := by ring
    _ ≤ c ^ 2 / 2 * 1.1 ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ c ^ 2 := by nlinarith [sq_nonneg c]

end Torus

/-! ### The norm of a periodisation -/

/-- Two different sites have different projections on all large tori. -/
private theorem eventually_proj_ne {x y : Site} (h : y ≠ x) : ∀ᶠ N : ℕ+ in atTop, torusProj N y ≠ torusProj N x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  filter_upwards [eventually_ge_atTop (⟨(y i - x i).natAbs + 1, Nat.succ_pos _⟩ : ℕ+)] with N hN he
  have h1 := congrFun he i
  simp only [torusProj] at h1
  have h2 : ((y i - x i : ℤ) : ZMod N) = 0 := by rw [Int.cast_sub, h1, sub_self]
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
  have h4 := Int.natAbs_dvd_natAbs.2 h3
  rw [Int.natAbs_natCast] at h4
  have h5 := Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 hi)) h4
  have h6 : (y i - x i).natAbs + 1 ≤ (N : ℕ) := hN
  omega

/-- `|v|²` for the periodisation tends to `|v|²` if `v ∈ ℓ¹(ℤ³)`. -/
private theorem tendsto_sqNorm_periodize {v : Field} (hv : Summable fun x => |v x|) : Tendsto (fun N : ℕ+ => sqNorm (periodize N v)) atTop (𝓝 (∑' x, v x ^ 2)) := by
  classical
  have hp (N : ℕ+) (z : TorusSite N) : periodize N v z = ∑' y, if torusProj N y = z then v y else 0 := by
    refine (tsum_subtype {x : Site | torusProj N x = z} v).trans (tsum_congr fun y => ?_)
    simp [Set.indicator_apply]
  have hle (N : ℕ+) (z : TorusSite N) (y : Site) : ‖if torusProj N y = z then v y else 0‖ ≤ |v y| := by
    split_ifs
    · exact le_rfl
    · simp
  have hb (N : ℕ+) (z : TorusSite N) : |periodize N v z| ≤ ∑' x, |v x| := by
    rw [hp]
    exact tsum_of_norm_bounded hv.hasSum (hle N z)
  have h1 (N : ℕ+) : sqNorm (periodize N v) = ∑' x, v x * periodize N v (torusProj N x) := by
    have hs : Summable fun x => v x * periodize N v (torusProj N x) := by
      refine .of_norm_bounded (hv.mul_right (∑' x, |v x|)) fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb N _) (abs_nonneg _)
    have h2 := (hs.hasSum.tsum_fiberwise (torusProj N)).tsum_eq
    rw [← h2, tsum_fintype, sqNorm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [sq, periodize, ← tsum_mul_right]
    refine tsum_congr fun x => ?_
    have hx : torusProj N (x : Site) = z := x.2
    rw [hx, periodize]
  simp only [h1]
  refine tendsto_tsum_of_dominated_convergence (bound := fun x => |v x| * ∑' x, |v x|) (hv.mul_right _) (fun x => ?_) (.of_forall fun N x => ?_)
  · rw [sq]
    refine Tendsto.const_mul _ ?_
    simp only [hp]
    have h3 : ∑' y, (if y = x then v y else 0) = v x := by rw [tsum_ite_eq]
    refine Eq.subst (motive := fun t => Tendsto _ _ (𝓝 t)) h3 ?_
    refine tendsto_tsum_of_dominated_convergence (bound := fun y => |v y|) hv (fun y => ?_) (.of_forall fun N y => hle N _ y)
    rcases eq_or_ne y x with rfl | hy
    · simp
    · simp only [hy, ite_false]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_proj_ne hy] with N hN
      rw [ite_eq_right hN]
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb N _) (abs_nonneg _)

end ToSpins

open ToSpins

/-- **The wave packet is a smoothed function** (`Phi44Eps.PacketIsSmooth.Stmt`, line 7987). -/
theorem packetIsSmooth : Phi44Eps.PacketIsSmooth.Stmt := by
  intro c _
  refine ⟨Real.exp (2 * c ^ 2), Real.exp_pos _, fun ψ L hL => ⟨fun N _ => exists_packet ψ hL, ?_⟩⟩
  obtain ⟨C, -, h⟩ := packetWaveNorms ψ
  rw [← (h L hL).2.2.1]
  exact tendsto_sqNorm_periodize (h L hL).1

end Phi44Eps.Proofs
