module

public import Phi44.Defs.S7.ReferenceZ4
import Phi44.Proofs.S7.Ref.RealSymbol
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.S7.RefZ4.LinkRows
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Phi44.Proofs.S7.RefZ4Kernels.Fourier
import Phi44.Proofs.S7.RefZ4Kernels.Volume

/-!
# The reference form bound on the real momentum box

The momenta of the even tori are dense modulo the momentum periods. This carries
the symbol estimates of paper lines 654–658 to the real torus. At mass zero
the form bound holds at every nonzero momentum.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.RefZ4Form

open RefZ4Volume

private theorem grid_limit (q : Fin 4 → ℝ) :
    ∃ (j : ∀ n : ℕ, TorusSite (side n)) (v : ℕ → Site),
      Tendsto (fun n : ℕ => fun k => torusMomentum (j n) k + (v n k : ℝ) * (2 * Real.pi))
        atTop (𝓝 q) := by
  let L := 2 * Real.pi
  have hL : 0 < L := by unfold L; positivity [Real.pi_pos]
  let z (n : ℕ) (k : Fin 4) : ℤ := ⌊q k * (side n : ℝ) / L⌋
  let j (n : ℕ) : TorusSite (side n) := fun k => (z n k : ZMod (side n))
  let v (n : ℕ) (k : Fin 4) : ℤ := z n k / (side n : ℤ)
  refine ⟨j, v, tendsto_pi_nhds.mpr fun k => ?_⟩
  have he (n : ℕ) : torusMomentum (j n) k + (v n k : ℝ) * L =
      (z n k : ℝ) * L / (side n : ℝ) := by
    have hz : ((j n k).val : ℤ) + (side n : ℤ) * v n k = z n k := by
      rw [show (j n k) = (z n k : ZMod (side n)) from rfl, ZMod.val_intCast]
      exact Int.emod_add_mul_ediv _ _
    have hz' : ((j n k).val : ℝ) + (side n : ℝ) * (v n k : ℝ) = (z n k : ℝ) := by exact_mod_cast hz
    unfold torusMomentum
    change L * ((j n k).val : ℝ) / (side n : ℝ) + (v n k : ℝ) * L = _
    have hn : (side n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    calc
      _ = (L * ((j n k).val : ℝ) + (v n k : ℝ) * L * (side n : ℝ)) / (side n : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ hn]
      _ = _ := by
        rw [← hz']
        congr 1
        ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := (eventually_atTop.mp (refZ4_eventually_side (L / ε)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hn := hn₀ n hn
  change dist (torusMomentum (j n) k + (v n k : ℝ) * L) (q k) < ε
  rw [he, Real.dist_eq, abs_lt]
  have hN : 0 < (side n : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hlo := Int.floor_le (q k * (side n : ℝ) / L)
  have hhi := Int.lt_floor_add_one (q k * (side n : ℝ) / L)
  change (z n k : ℝ) ≤ _ at hlo
  change _ < (z n k : ℝ) + 1 at hhi
  have h1 := (le_div_iff₀ hL).mp hlo
  have h2 := (div_lt_iff₀ hL).mp hhi
  have h3 := (div_lt_iff₀ hε).mp hn
  constructor
  · have hh : q k - ε < (z n k : ℝ) * L / (side n : ℝ) := by
      apply (lt_div_iff₀ hN).mpr
      linarith only [h2, h3]
    linarith only [hh]
  · have hh : (z n k : ℝ) * L / (side n : ℝ) ≤ q k := (div_le_iff₀ hN).mpr h1
    linarith only [hh, hε]

private theorem omega_shift (q : Fin 4 → ℝ) (v : Site) :
    omegaSymbol (fun k => q k + (v k : ℝ) * (2 * Real.pi)) = omegaSymbol q := by
  unfold omegaSymbol
  exact Finset.sum_congr rfl fun k _ => by rw [Real.cos_add_int_mul_two_pi]

private theorem form_pos {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (q : Fin 4 → ℝ) :
    (1 / 36 : ℝ) * (omegaSymbol q + t) ≤ (refSymbol b m ν t q)⁻¹ ∧
      (refSymbol b m ν t q)⁻¹ ≤ 3072 * (omegaSymbol q + t) := by
  obtain ⟨j, v, hq⟩ := grid_limit q
  have hν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hOc : Continuous omegaSymbol := by unfold omegaSymbol; fun_prop
  have hc := (RefZ4Fourier.covarianceData b ho m hν'.le ht.1).2.1
  have hrc : Continuous (fun q => (refSymbol b m ν t q)⁻¹) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp hc
  have hω := (hOc.tendsto q).comp hq
  have hR := (hrc.tendsto q).comp hq
  have hd (n : ℕ) :
      (1 / 36 : ℝ) * (omegaSymbol (torusMomentum (j n)) + t) ≤ (refSymbol b m ν t (torusMomentum (j n)))⁻¹ ∧
      (refSymbol b m ν t (torusMomentum (j n)))⁻¹ ≤ 3072 * (omegaSymbol (torusMomentum (j n)) + t) := by
    let W := omegaSymbol (torusMomentum (j n)) + t
    have hW : 0 < W := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))) ht.1
    have hs := refCov_symbol_bounds (gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave) torusFourier hb ho m hν ht (j n)
    have hL : 0 < (1 / 3072 : ℝ) / W := div_pos (by norm_num) hW
    have hl := inv_anti₀ (hL.trans_le hs.1) hs.2
    have hu := inv_anti₀ hL hs.1
    change (36 / W)⁻¹ ≤ (refSymbol b m ν t (torusMomentum (j n)))⁻¹ at hl
    change (refSymbol b m ν t (torusMomentum (j n)))⁻¹ ≤ ((1 / 3072 : ℝ) / W)⁻¹ at hu
    rw [inv_div, div_eq_inv_mul W] at hl
    rw [inv_div, div_eq_inv_mul W] at hu
    exact ⟨by simpa only [one_div] using hl, by norm_num at hu ⊢; exact hu⟩
  have hd' : ∀ᶠ n in atTop,
      (1 / 36 : ℝ) * (omegaSymbol (fun k => torusMomentum (j n) k + (v n k : ℝ) * (2 * Real.pi)) + t) ≤
        (refSymbol b m ν t (fun k => torusMomentum (j n) k + (v n k : ℝ) * (2 * Real.pi)))⁻¹ ∧
      (refSymbol b m ν t (fun k => torusMomentum (j n) k + (v n k : ℝ) * (2 * Real.pi)))⁻¹ ≤
        3072 * (omegaSymbol (fun k => torusMomentum (j n) k + (v n k : ℝ) * (2 * Real.pi)) + t) := by
    exact Eventually.of_forall fun n => by
      rw [omega_shift]
      have he := referenceChain_refSymbolTranslate b ho m ν t (torusMomentum (j n)) (v n)
      simp only [mul_comm (2 * Real.pi)] at he
      rw [he]
      exact hd n
  exact ⟨le_of_tendsto_of_tendsto ((hω.add_const t).const_mul _) hR (hd'.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hR ((hω.add_const t).const_mul _) (hd'.mono fun _ h => h.2)⟩

private theorem omega_nonneg (p : Fin 4 → ℝ) : 0 ≤ omegaSymbol p :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (p j)))

private theorem omega_le (p : Fin 4 → ℝ) : omegaSymbol p ≤ 16 := by
  calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by
      linarith only [Real.neg_one_le_cos (p j)]
    _ = _ := by norm_num

private theorem omega_pos_on_box {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (h0 : q ≠ 0) :
    0 < omegaSymbol q := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h0
  have hc : Real.cos (q j) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun he => hj ?_
    have h := hq j (Set.mem_univ _)
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h.1, Real.pi_pos])
      (by linarith [h.2, Real.pi_pos])).mp he
  exact (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hc)).trans_le
    (Finset.single_le_sum (f := fun i => 2 * (1 - Real.cos (q i)))
      (fun i _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (q i))))
      (Finset.mem_univ j))

private theorem omega_pos_alias {s : ℕ} [NeZero s] {q : Fin 4 → ℝ}
    (hω : 0 < omegaSymbol q) (k : Fin 4 → Fin s) :
    0 < omegaSymbol (aliasMomentum s q k) := by
  by_contra! h
  have he : omegaSymbol (aliasMomentum s q k) = 0 := le_antisymm h (omega_nonneg _)
  have hc (j : Fin 4) : Real.cos (aliasMomentum s q k j) = 1 := by
    have hh := Finset.single_le_sum
      (f := fun i => 2 * (1 - Real.cos (aliasMomentum s q k i)))
      (fun i _ => mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Real.cos_le_one (aliasMomentum s q k i))))
      (Finset.mem_univ j)
    change _ ≤ omegaSymbol (aliasMomentum s q k) at hh
    linarith only [he, hh, Real.cos_le_one (aliasMomentum s q k j)]
  have hcq (j : Fin 4) : Real.cos (q j) = 1 := by
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (hc j)
    have ha : (s : ℝ) * aliasMomentum s q k j = q j + (k j : ℕ) * (2 * Real.pi) := by
      unfold aliasMomentum
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s)]
    rw [← hn] at ha
    rw [← Real.cos_add_nat_mul_two_pi (q j) (k j : ℕ), ← ha]
    rw [show (s : ℝ) * (n * (2 * Real.pi)) = ((s : ℤ) * n : ℤ) * (2 * Real.pi) by
      push_cast; ring]
    exact Real.cos_int_mul_two_pi _
  simp [omegaSymbol, hcq] at hω

private theorem aliasA_pos {s : ℕ} [NeZero s] {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q)
    (k : Fin 4 → Fin s) : 0 < aliasA s ν t q k := by
  have hB : 0 < 1 - omegaSymbol (aliasMomentum s q k) / 64 := by linarith [omega_le (aliasMomentum s q k)]
  unfold aliasA
  exact add_pos_of_pos_of_nonneg
    (div_pos (mul_pos (mul_pos hν (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos s))))
      (omega_pos_alias hω k)) hB) ht

private theorem continuousAt_cov_mass {b : ℕ} [NeZero b] (m : ℕ) {ν : ℝ}
    (hν : 0 < ν) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q) :
    ContinuousAt (fun t => refSymbol b m ν t q) 0 := by
  unfold refSymbol
  apply continuousAt_const.add
  have h (k : Fin 4 → Fin (b ^ m)) :
      ContinuousAt (fun t => aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) ν t q k) 0 :=
    continuousAt_const.div (by unfold aliasA; fun_prop) (aliasA_pos hν le_rfl hω k).ne'
  exact tendsto_finsetSum _ (fun k _ => (h k).tendsto)

private theorem alias_one (q : Fin 4 → ℝ) (k : Fin 4 → Fin 1) :
    aliasMomentum 1 q k = q := by
  funext j
  simp [aliasMomentum]

/-- The two-sided symbol bound of Proposition 7.1 on the lattice. -/
public theorem form_bounds {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (q : Fin 4 → ℝ) (hq : q ∈ momentumBox) (h0 : 0 < t ∨ q ≠ 0) :
    (1 / 36 : ℝ) * (omegaSymbol q + t) ≤ (refSymbol b m ν t q)⁻¹ ∧
      (refSymbol b m ν t q)⁻¹ ≤ 3072 * (omegaSymbol q + t) := by
  rcases eq_or_lt_of_le ht.1 with h | hp
  · subst t
    have hq₀ := h0.resolve_left (lt_irrefl _)
    have hν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
    have hC := continuousAt_cov_mass (b := b) m hν' (omega_pos_on_box hq hq₀)
    have hn := referenceChain_refSymbolAlias_ne_zero (b := b) (s := 1) m hν.1 le_rfl hq hq₀ 0
    rw [alias_one] at hn
    have hT : Tendsto (fun u => (refSymbol b m ν u q)⁻¹) (𝓝[>] 0)
        (𝓝 ((refSymbol b m ν 0 q)⁻¹)) :=
      (hC.inv₀ hn).tendsto.mono_left nhdsWithin_le_nhds
    have hW : Tendsto (fun u : ℝ => omegaSymbol q + u) (𝓝[>] 0) (𝓝 (omegaSymbol q + 0)) :=
      (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hle : ∀ᶠ u in 𝓝[>] 0, (1 / 36 : ℝ) * (omegaSymbol q + u) ≤ (refSymbol b m ν u q)⁻¹ ∧
        (refSymbol b m ν u q)⁻¹ ≤ 3072 * (omegaSymbol q + u) := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu using form_pos hb ho m hν hu q
    exact ⟨le_of_tendsto_of_tendsto (hW.const_mul _) hT (hle.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto hT (hW.const_mul _) (hle.mono fun _ h => h.2)⟩
  · exact form_pos hb ho m hν ⟨hp, ht.2⟩ q

end Phi44.Proofs.RefZ4Form
