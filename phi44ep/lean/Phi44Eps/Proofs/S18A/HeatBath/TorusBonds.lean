module

public import Phi44Eps.Proofs.S18A.HeatBath.Weighted
public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.Foundations.Green.Inverse
import Phi44Eps.Proofs.Foundations.InteractionWeight.Weight
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FinCases

/-!
# The bonds of the torus, with the weight `1 + |x - y|`

Paper `paper/phi44eps.tex`, lines 9376 and 9398–9407. By (e.ferro.kernels) `|A(x)| ≤ C|x|^{-3-α}` with `α > 1`, so `W_ε = ∑ₓ (1+|x|)|A(x)|` is finite (`bondWeight`). The matrix of the torus
is the sum over the periodic images, and the periodic distance is at most the distance. So the weighted row sums of the bonds of every torus are at most `W_ε`. The entries at two fixed
sites converge to those on `ℤ³` as the side tends to infinity.
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.IsingResponse

open HeatBath

/-! ### The first moment of `A` -/

private noncomputable def lineWeight (n : ℤ) : ℝ := (1 + |(n : ℝ)|) ^ (-(7 / 6) : ℝ)

private theorem lineWeight_nonneg (n : ℤ) : 0 ≤ lineWeight n := by unfold lineWeight; positivity

private theorem summable_lineWeight : Summable lineWeight := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => |(n : ℝ)| ^ (-(7 / 6) : ℝ)) (Real.summable_abs_int_rpow (by norm_num)) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  have hn' : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  rw [Real.norm_of_nonneg (lineWeight_nonneg n)]
  exact Real.rpow_le_rpow_of_nonpos hn' (by linarith) (by norm_num)

private theorem summable_majorant : Summable fun x : Site => (1 + siteNorm x) ^ (-(7 / 2) : ℝ) := by
  have h := (summable_lineWeight.mul_of_nonneg (summable_lineWeight.mul_of_nonneg summable_lineWeight lineWeight_nonneg lineWeight_nonneg)
    lineWeight_nonneg fun p => mul_nonneg (lineWeight_nonneg _) (lineWeight_nonneg _)).comp_injective
      (i := fun m : Site => (m 0, m 1, m 2)) (by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    funext i
    fin_cases i
    · exact hab.1
    · exact hab.2.1
    · exact hab.2.2)
  have h0 (x : Site) := DynWeight.siteNorm_nonneg x
  refine Summable.of_nonneg_of_le (fun x => Real.rpow_nonneg (by linarith [h0 x]) _) (fun x => ?_) h
  have hpos : 0 < 1 + siteNorm x := by linarith [h0 x]
  have hk (k : Fin 3) : (1 + siteNorm x) ^ (-(7 / 6) : ℝ) ≤ lineWeight (x k) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [KernelBounds.abs_coord_le_siteNorm x k]) (by norm_num)
  have h1 : 0 ≤ (1 + siteNorm x) ^ (-(7 / 6) : ℝ) := by positivity
  calc (1 + siteNorm x) ^ (-(7 / 2) : ℝ)
      = (1 + siteNorm x) ^ (-(7 / 6) : ℝ) * ((1 + siteNorm x) ^ (-(7 / 6) : ℝ) * (1 + siteNorm x) ^ (-(7 / 6) : ℝ)) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        norm_num
    _ ≤ lineWeight (x 0) * (lineWeight (x 1) * lineWeight (x 2)) :=
        mul_le_mul (hk 0) (mul_le_mul (hk 1) (hk 2) h1 (lineWeight_nonneg _)) (mul_nonneg h1 h1) (lineWeight_nonneg _)

variable {ε : ℝ}

/-- `∑ₓ (1+|x|) |A(x)| < ∞`, since `α > 1`. -/
private theorem summable_weighted (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : Summable fun x : Site => (1 + siteNorm x) * |kineticKernel ε x| := by
  obtain ⟨c, hc, C, hC⟩ := kineticKernelBounds
  refine Summable.of_norm_bounded_eventually (g := fun x : Site => |C| * 2 ^ (9 / 2 : ℝ) * (1 + siteNorm x) ^ (-(7 / 2) : ℝ)) (summable_majorant.mul_left _) ?_
  filter_upwards [(Set.finite_singleton (0 : Site)).compl_mem_cofinite] with x hx
  obtain ⟨hlow, hup, -⟩ := (hC ε hε).1 x hx
  have h1 : 1 ≤ siteNorm x := DynWeight.one_le_siteNorm hx
  have hp : 0 < siteNorm x := by linarith
  have hA : |kineticKernel ε x| ≤ |C| * siteNorm x ^ (-(9 / 2) : ℝ) := by
    rw [abs_of_nonpos (by linarith [mul_nonneg hc.le (Real.rpow_nonneg hp.le (-3 - alphaExp ε))])]
    exact hup.trans (mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le h1 (by unfold alphaExp; linarith [hε.1])) (Real.rpow_nonneg hp.le _) (abs_nonneg C))
  have h2 : siteNorm x ^ (-(9 / 2) : ℝ) ≤ 2 ^ (9 / 2 : ℝ) * (1 + siteNorm x) ^ (-(9 / 2) : ℝ) := by
    have h3 : (2 * siteNorm x) ^ (-(9 / 2) : ℝ) ≤ (1 + siteNorm x) ^ (-(9 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have h4 : (2 : ℝ) ^ (9 / 2 : ℝ) * 2 ^ (-(9 / 2) : ℝ) = 1 := by rw [← Real.rpow_add two_pos]; norm_num
    rw [Real.mul_rpow two_pos.le hp.le] at h3
    calc siteNorm x ^ (-(9 / 2) : ℝ) = 2 ^ (9 / 2 : ℝ) * (2 ^ (-(9 / 2) : ℝ) * siteNorm x ^ (-(9 / 2) : ℝ)) := by rw [← mul_assoc, h4, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : (1 + siteNorm x) * (1 + siteNorm x) ^ (-(9 / 2) : ℝ) = (1 + siteNorm x) ^ (-(7 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' (by linarith) (by norm_num)]
    norm_num
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (abs_nonneg _))]
  calc (1 + siteNorm x) * |kineticKernel ε x| ≤ (1 + siteNorm x) * (|C| * (2 ^ (9 / 2 : ℝ) * (1 + siteNorm x) ^ (-(9 / 2) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))) (by linarith)
    _ = |C| * 2 ^ (9 / 2 : ℝ) * ((1 + siteNorm x) * (1 + siteNorm x) ^ (-(9 / 2) : ℝ)) := by ring
    _ = _ := by rw [h5]

/-- `W_ε = ∑ₓ (1+|x|) |A(x)|`. -/
noncomputable def bondWeight (ε : ℝ) : ℝ := ∑' x : Site, (1 + siteNorm x) * |kineticKernel ε x|

theorem bondWeight_nonneg (ε : ℝ) : 0 ≤ bondWeight ε :=
  tsum_nonneg fun x => mul_nonneg (by linarith [DynWeight.siteNorm_nonneg x]) (abs_nonneg _)

/-! ### The torus -/

variable {N : ℕ} [NeZero N]

/-- The weight `1 + |x - y|` with the periodic distance. -/
@[expose] noncomputable def torusWeight (N : ℕ) (x y : TorusSite N) : ℝ := 1 + torusNorm (x - y)

omit [NeZero N] in
private theorem torusNorm_neg (x : TorusSite N) : torusNorm (-x) ≤ torusNorm x := by
  unfold torusNorm
  rw [siteNorm_eq, siteNorm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => sq_le_sq.2 ?_)
  have h : |torusRep (-x) k| = |torusRep x k| := by
    simp only [torusRep, Pi.neg_apply, abs_neg, Int.abs_eq_natAbs, ZMod.natAbs_valMinAbs_neg]
  exact_mod_cast h.le

omit [NeZero N] in
theorem isPairWeight_torus : IsPairWeight (torusWeight N) where
  one_le x y := le_add_of_nonneg_right (FiniteSet.torusNorm_nonneg _)
  self x := by rw [torusWeight, sub_self, FiniteSet.torusNorm_zero, add_zero]
  mul x y z := by
    have h := FiniteSet.torusNorm_add_le (x - z) (z - y)
    rw [sub_add_sub_cancel] at h
    have h1 := FiniteSet.torusNorm_nonneg (x - z)
    have h2 := FiniteSet.torusNorm_nonneg (z - y)
    unfold torusWeight
    nlinarith only [h, mul_nonneg h1 h2]
  symm x y := by
    have h1 := torusNorm_neg (x - y)
    have h2 := torusNorm_neg (y - x)
    rw [neg_sub] at h1 h2
    exact congrArg (1 + ·) (le_antisymm h2 h1)

/-- The weighted row sums of the bonds are at most `W_ε` on every torus and for every mass. -/
theorem weighted_bond_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (x : TorusSite N) :
    ∑ y, torusWeight N x y * bondMatrix (torusMatrix N ε lam 0) x y ≤ bondWeight ε := by
  have hε1 : ε < 1 := by linarith [hε.2]
  let f : Site → ℝ := fun z => (1 + siteNorm z) * |kineticKernel ε z|
  have hf0 (z : Site) : 0 ≤ f z := mul_nonneg (by linarith [DynWeight.siteNorm_nonneg z]) (abs_nonneg _)
  have hf : Summable f := summable_weighted hε
  have h1 (a : TorusSite N) : Summable fun z : Site => if torusProj N z = a then f z else 0 :=
    hf.of_nonneg_of_le (fun z => by split_ifs <;> simp [hf0]) fun z => by split_ifs <;> simp [hf0]
  have h2 (a : TorusSite N) : (1 + torusNorm a) * |torusKineticKernel N ε a| ≤ ∑' z : Site, if torusProj N z = a then f z else 0 := by
    have h3 := (Periodisation.hasSum_torusKineticKernel N hε.1 hε1 a).mul_left (1 + torusNorm a)
    have h4 : (1 + torusNorm a) * |torusKineticKernel N ε a| = ‖(1 + torusNorm a) * torusKineticKernel N ε a‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by linarith [FiniteSet.torusNorm_nonneg a]), Real.norm_eq_abs]
    rw [h4, ← h3.tsum_eq]
    refine tsum_of_norm_bounded (h1 a).hasSum fun z => ?_
    split_ifs with hz
    · rw [norm_mul, Real.norm_of_nonneg (by linarith [FiniteSet.torusNorm_nonneg a]), Real.norm_eq_abs, ← hz]
      exact mul_le_mul_of_nonneg_right (add_le_add_right (FiniteSet.torusNorm_torusProj_le z) 1) (abs_nonneg _)
    · simp
  calc ∑ y, torusWeight N x y * bondMatrix (torusMatrix N ε lam 0) x y ≤ ∑ y, (1 + torusNorm (x - y)) * |torusKineticKernel N ε (x - y)| := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (isPairWeight_torus.one_le x y))
        rcases eq_or_ne x y with rfl | hxy
        · rw [bondMatrix_self]
          exact abs_nonneg _
        · rw [bondMatrix_of_ne _ hxy]
          simp only [torusMatrix, hxy, ite_false, Pi.zero_apply, add_zero]
          exact neg_le_abs _
    _ = ∑ a, (1 + torusNorm a) * |torusKineticKernel N ε a| := Equiv.sum_comp (Equiv.subLeft x) fun a => (1 + torusNorm a) * |torusKineticKernel N ε a|
    _ ≤ ∑ a, ∑' z : Site, (if torusProj N z = a then f z else 0) := Finset.sum_le_sum fun a _ => h2 a
    _ = bondWeight ε := (Periodisation.hasSum_of_fibres N fun a => (h1 a).hasSum).tsum_eq.symm

/-- A site of the torus outside the box `[-n,n]³` is far from a fixed site. -/
theorem le_torusWeight {n : ℕ} (y : Site) {z : TorusSite N} (hz : torusRep z ∉ box n) : (n : ℝ) - siteNorm y ≤ torusWeight N (torusProj N y) z := by
  obtain ⟨k, hk⟩ : ∃ k, (n : ℝ) ≤ |(torusRep z k : ℝ)| := by
    by_contra hc
    push Not at hc
    refine hz (Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (abs_le.1 ?_))
    exact_mod_cast (hc k).le
  have h1 : (n : ℝ) ≤ torusNorm z := hk.trans (KernelBounds.abs_coord_le_siteNorm _ k)
  have h2 := FiniteSet.torusNorm_add_le (torusProj N y) (z - torusProj N y)
  rw [add_sub_cancel] at h2
  have h3 := torusNorm_neg (torusProj N y - z)
  rw [neg_sub] at h3
  have h4 := FiniteSet.torusNorm_torusProj_le (N := N) y
  unfold torusWeight
  linarith

/-- The entries of `A` on the torus converge to those on `ℤ³`. -/
theorem tendsto_torusKineticKernel (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {ι : Type*} {l : Filter ι} {Ns : ι → ℕ} [∀ i, NeZero (Ns i)] (hN : Tendsto Ns l atTop) (x : Site) :
    Tendsto (fun i => torusKineticKernel (Ns i) ε (torusProj (Ns i) x)) l (𝓝 (kineticKernel ε x)) := by
  have hε1 : ε < 1 := by linarith [hε.2]
  have hs : Summable fun z => |kineticKernel ε z| := (Green.summable_kineticKernel hε.1 hε1).abs
  have h1 : Tendsto (fun i => ∑' z : Site, if torusProj (Ns i) z = torusProj (Ns i) x then kineticKernel ε z else 0) l (𝓝 (∑' z : Site, if z = x then kineticKernel ε z else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun z => ?_) (Eventually.of_forall fun i z => by split_ifs <;> simp)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n, hn⟩ := FiniteSet.exists_subset_box {x, z}
    filter_upwards [hN.eventually_ge_atTop (2 * n + 1)] with i hi
    have hc (u : Site) (hu : u ∈ ({x, z} : Finset Site)) : InTorusCube (Ns i) u := FiniteSet.inTorusCube_of_mem_box hi (hn hu)
    have he : torusProj (Ns i) z = torusProj (Ns i) x ↔ z = x :=
      ⟨fun h => by rw [← hc z (by simp), ← hc x (by simp), h], fun h => by rw [h]⟩
    simp only [he]
  rw [tsum_ite_eq] at h1
  exact h1.congr fun i => (Periodisation.hasSum_torusKineticKernel (Ns i) hε.1 hε1 _).tsum_eq

end Phi44Eps.Proofs.IsingResponse
