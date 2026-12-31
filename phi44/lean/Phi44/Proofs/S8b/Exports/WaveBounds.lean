module

public import Phi44.Proofs.S8b.Exports.ChainVariance
public import Phi44.Proofs.S8b.Exports.AliasDispersion
public import Phi44.Proofs.S8b.Exports.Infrared
import Phi44.Proofs.S8b.Exports.Scale
import Phi44.Proofs.S8b.Exports.Wave
import Phi44.Proofs.S1011.Cov.AliasMass
import Phi44.Proofs.S7.Ref.RealSymbol

/-! The alias variance and nonzero-mode infrared estimate in paper lines 2619–2625. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal

private theorem memLp_two_of_site_bound {V : Type*} {μ : Measure (V → ℝ)}
    (x : V) {C : ℝ} (h : (∫⁻ φ, ‖φ x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal C) :
    MemLp (fun φ => φ x) 2 μ := by
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
  · exact h.trans_lt ENNReal.ofReal_lt_top
  · exact (measurable_pi_apply x).aestronglyMeasurable

private theorem sqNorm_toReal_of_wave {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    (p : TorusSite L) :
    (sqNorm μ (wave p)).toReal = ∫ φ, ‖wave p φ‖ ^ 2 ∂μ := by
  rw [sqNorm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      ((exports_wave_contDiff p).continuous.aestronglyMeasurable.norm.pow 2)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem alias_smoothing_bounds {L : ℕ} [NeZero L] (p : TorusSite L) :
    (3 / 4 : ℝ) ≤ 1 - omegaSymbol (torusMomentum p) / 64 ∧
      1 - omegaSymbol (torusMomentum p) / 64 ≤ 1 := by
  have hw := exports_omega_bounds p
  have hnon := (show 0 ≤ (4 / Real.pi ^ 2) * momNorm p ^ 2 by positivity).trans hw.1
  constructor <;> linarith only [hnon, hw.2.2]

/-- At every retained level, the alias formula leaves an independent Gaussian
contribution between zero and three (paper lines 2618–2620). -/
public theorem exports_alias_variance_bounds (hChain : LevelLawChain.Stmt)
    (hp : GaussianReference.planeWave.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g) (ho : Odd b) (hb : 3 ≤ b)
    {n m : ℕ} (hm : m ≤ n) (hM : m ≤ M) (hMom : SubGaussianMoments b Q M C mass g n)
    (j : TorusSite (levelSide Q b M m)) :
    let N := levelSide Q b M m
    let s := b ^ m
    let A := (s : ℝ)⁻¹ ^ 2 * ∑ k : Fin 4 → Fin s,
      let p := covariance_aliasIndex j k
      let B := 1 - omegaSymbol (torusMomentum p) / 64
      aliasF s (torusMomentum j) k ^ 2 * B ^ 2 * (sqNorm (torusGibbs (s * N) mass g) (wave p)).toReal
    A ≤ (sqNorm (levelLaw b Q M mass g m) (wave j)).toReal ∧
      (sqNorm (levelLaw b Q M mass g m) (wave j)).toReal ≤ A + 3 := by
  intro N s A
  obtain ⟨hl, hs⟩ := hMom 2 le_rfl
  have he := exports_chain_wave_variance hChain hp hg ho m hM
    (fun l h x => memLp_two_of_site_bound x (hl l (h.trans hm) x))
    (fun x => memLp_two_of_site_bound x (hs x)) j
  dsimp only at he
  let f (k : Fin 4 → Fin s) := aliasF s (torusMomentum j) k
  let B (k : Fin 4 → Fin s) := 1 - omegaSymbol (torusMomentum (covariance_aliasIndex j k)) / 64
  let G (k : Fin 4 → Fin s) :=
    (sqNorm (torusGibbs (s * N) mass g) (wave (covariance_aliasIndex j k))).toReal
  simp_rw [← sqNorm_toReal_of_wave] at he
  change _ = tau b m + (s : ℝ)⁻¹ ^ 2 * ∑ k, f k ^ 2 * (B k ^ 2 * G k + B k / 64) at he
  simp_rw [mul_add] at he
  rw [Finset.sum_add_distrib, mul_add] at he
  let E := (s : ℝ)⁻¹ ^ 2 * ∑ k, f k ^ 2 * (B k / 64)
  have he' : (sqNorm (levelLaw b Q M mass g m) (wave j)).toReal = A + (tau b m + E) := by
    rw [he]
    dsimp only [A, E, f, B, G]
    simp_rw [mul_assoc]
    ring
  have hB (k : Fin 4 → Fin s) : 0 ≤ B k ∧ B k ≤ 1 :=
    let h := alias_smoothing_bounds (covariance_aliasIndex j k)
    ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4).trans h.1, h.2⟩
  have hE₀ : 0 ≤ E := mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (div_nonneg (hB k).1 (by norm_num)))
  have hE₁ : E ≤ 1 := by
    have hh : ∑ k, f k ^ 2 * (B k / 64) ≤ 1 := by
      calc
        _ ≤ ∑ k, f k ^ 2 := Finset.sum_le_sum fun k _ =>
          mul_le_of_le_one_right (sq_nonneg _) (by linarith only [(hB k).2])
        _ = 1 := covariance_aliasF_sq_sum hp ho.pow j
    have hsinv : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos s)
    calc
      E ≤ (s : ℝ)⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ ≤ 1 := by simpa only [mul_one, one_pow] using pow_le_pow_left₀ (by positivity) hsinv 2
  have ht := tau_mem_Icc hb m
  rw [he']
  exact ⟨by linarith only [ht.1, hE₀], by linarith only [ht.2, hE₁]⟩

private theorem momNorm_pos_of_ne_zero {L : ℕ} [NeZero L] {j : TorusSite L} (hj : j ≠ 0) :
    0 < momNorm j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
  have hn : (j i).valMinAbs ≠ 0 := ZMod.valMinAbs_eq_zero _ |>.not.mpr hi
  unfold momNorm
  apply Real.sqrt_pos_of_pos
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k =>
    (2 * Real.pi * ((j k).valMinAbs : ℝ) / L) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hn' : ((j i).valMinAbs : ℝ) ≠ 0 := by exact_mod_cast hn
  exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hn') hL)

/-- The nonzero-mode part of paper line 2625. -/
public theorem exports_level_wave_nonzero_bound (hChain : LevelLawChain.Stmt)
    (hp : GaussianReference.planeWave.Stmt) (hIR : InfraredBound.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g) (ho : Odd b) (hb : 3 ≤ b)
    (hQ : Even Q) {n m : ℕ} (hm : m ≤ n) (hM : m ≤ M)
    (hMom : SubGaussianMoments b Q M C mass g n) {j : TorusSite (levelSide Q b M m)} (hj : j ≠ 0) :
    (sqNorm (levelLaw b Q M mass g m) (wave j)).toReal ≤
      (49 * Real.pi ^ 2 / 4) * (momNorm j ^ 2)⁻¹ := by
  let N := levelSide Q b M m
  let s := b ^ m
  let D := (4 / Real.pi ^ 2) * momNorm j ^ 2
  have hD : 0 < D := mul_pos (by positivity) (sq_pos_of_pos (momNorm_pos_of_ne_zero hj))
  have hD₁ : D ≤ 16 := (exports_omega_bounds j).1.trans (exports_omega_bounds j).2.2
  have hL : Even (s * N) := by
    change Even (b ^ m * levelSide Q b M m)
    rw [← covariance_levelSide_split b Q M m hM]
    exact hQ.mul_right _
  let f (k : Fin 4 → Fin s) := aliasF s (torusMomentum j) k
  let p (k : Fin 4 → Fin s) := covariance_aliasIndex j k
  let G (k : Fin 4 → Fin s) := (sqNorm (torusGibbs (s * N) mass g) (wave (p k))).toReal
  let B (k : Fin 4 → Fin s) := 1 - omegaSymbol (torusMomentum (p k)) / 64
  have hterm (k : Fin 4 → Fin s) :
      (s : ℝ)⁻¹ ^ 2 * (f k ^ 2 * B k ^ 2 * G k) ≤ f k ^ 2 * D⁻¹ := by
    have hfold : (foldMomentum (p k) : TorusSite N) = j := by
      funext i
      rw [foldMomentum, ZMod.cast_eq_val, covariance_aliasIndex_val j k i,
        Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    have hw := exports_fold_omega (p k)
    rw [hfold] at hw
    have hwpos : 0 < omegaSymbol (torusMomentum (p k)) := by
      by_contra! h
      exact hD.not_ge (hw.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
    have hpn : p k ≠ 0 := by
      intro hz
      have hh : omegaSymbol (torusMomentum (p k)) = 0 := by
        rw [hz]
        simp [omegaSymbol, torusMomentum, ZMod.val_zero]
      exact hwpos.ne' hh
    have hG := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (exports_wave_infrared hIR (mass := mass) hg hL hpn hwpos)
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hwpos.le)] at hG
    have hB := alias_smoothing_bounds (p k)
    have hB₀ : 0 ≤ B k := (by norm_num : (0 : ℝ) ≤ 3 / 4).trans hB.1
    have hB₂ : B k ^ 2 ≤ 1 := pow_le_one₀ hB₀ hB.2
    have hscale : (s : ℝ)⁻¹ ^ 2 * (omegaSymbol (torusMomentum (p k)))⁻¹ ≤ D⁻¹ := by
      rw [inv_pow, ← mul_inv]
      exact inv_anti₀ hD hw
    calc
      _ = f k ^ 2 * ((s : ℝ)⁻¹ ^ 2 * (B k ^ 2 * G k)) := by ring
      _ ≤ f k ^ 2 * ((s : ℝ)⁻¹ ^ 2 * (omegaSymbol (torusMomentum (p k)))⁻¹) := by
        gcongr
        exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hB₂).trans hG
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (sq_nonneg _)
  have hA : (s : ℝ)⁻¹ ^ 2 * (∑ k, f k ^ 2 * B k ^ 2 * G k) ≤ D⁻¹ := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ k, f k ^ 2 * D⁻¹ := Finset.sum_le_sum fun k _ => hterm k
      _ = D⁻¹ := by rw [← Finset.sum_mul, show (∑ k, f k ^ 2) = 1 from
        covariance_aliasF_sq_sum hp ho.pow j, one_mul]
  have hvar := (exports_alias_variance_bounds hChain hp hg ho hb hm hM hMom j).2
  change _ ≤ (s : ℝ)⁻¹ ^ 2 * (∑ k, f k ^ 2 * B k ^ 2 * G k) + 3 at hvar
  refine hvar.trans ((add_le_add_left hA 3).trans ?_)
  have h13 : D⁻¹ + 3 ≤ 49 * D⁻¹ := by
    rw [show (49 : ℝ) * D⁻¹ = 49 / D by ring]
    apply (le_div_iff₀ hD).mpr
    rw [add_mul, inv_mul_cancel₀ hD.ne']
    linarith only [hD₁]
  refine h13.trans_eq ?_
  dsimp only [D]
  have hj' := (momNorm_pos_of_ne_zero hj).ne'
  field_simp [Real.pi_ne_zero, hj']

private theorem aliasF_zero_offcenter {s : ℕ} [NeZero s] {k : Fin 4 → Fin s} (hk : k ≠ 0) :
    aliasF s 0 k = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hn : (k i).val ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hki : (0 : ℝ) < (k i).val := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlt : ((k i).val : ℝ) < s := by exact_mod_cast (k i).isLt
  have hp : 0 < (k i).val * Real.pi / (s : ℝ) := by positivity
  have hpi : (k i).val * Real.pi / (s : ℝ) < Real.pi := by
    exact (div_lt_iff₀ hs).mpr (by nlinarith only [mul_lt_mul_of_pos_right hlt Real.pi_pos])
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have he : aliasMomentum s 0 k i / 2 = (k i).val * Real.pi / (s : ℝ) := by
    simp [aliasMomentum]
    ring
  have hnum : (s : ℝ) * aliasMomentum s 0 k i / 2 = (k i).val * Real.pi := by
    rw [mul_div_assoc, he]
    field_simp
  rw [aliasFactor, ite_eq_right, hnum, Real.sin_nat_mul_pi, zero_div]
  rw [he]
  exact (Real.sin_pos_of_pos_of_lt_pi hp hpi).ne'

private theorem zero_wave_side_congr {L L' : ℕ} [NeZero L] [NeZero L']
    (h : L = L') (mass g : ℝ) :
    (sqNorm (torusGibbs L mass g) (wave 0)).toReal =
      (sqNorm (torusGibbs L' mass g) (wave 0)).toReal := by
  subst L'
  rfl

/-- At zero momentum, the sole nonzero alias is the zero spin mode
(paper line 2627). -/
public theorem exports_zero_wave_alias (hChain : LevelLawChain.Stmt)
    (hp : GaussianReference.planeWave.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g) (ho : Odd b) (hb : 3 ≤ b)
    {n m : ℕ} (hm : m ≤ n) (hM : m ≤ M) (hMom : SubGaussianMoments b Q M C mass g n) :
    let V := (sqNorm (spinLaw b Q M mass g) (wave 0)).toReal
    let W := (sqNorm (levelLaw b Q M mass g m) (wave 0)).toReal
    ((b : ℝ) ^ m)⁻¹ ^ 2 * V ≤ W ∧ W ≤ ((b : ℝ) ^ m)⁻¹ ^ 2 * V + 3 := by
  let s := b ^ m
  let N := levelSide Q b M m
  let j : TorusSite N := 0
  let t (k : Fin 4 → Fin s) :=
    let p := covariance_aliasIndex j k
    let B := 1 - omegaSymbol (torusMomentum p) / 64
    aliasF s (torusMomentum j) k ^ 2 * B ^ 2 * (sqNorm (torusGibbs (s * N) mass g) (wave p)).toReal
  have hj : torusMomentum j = 0 := by
    funext i
    simp [j, torusMomentum, ZMod.val_zero]
  have hw : covariance_aliasIndex j (0 : Fin 4 → Fin s) = 0 := by
    funext i
    apply ZMod.val_injective
    simp [covariance_aliasIndex_val, j, ZMod.val_zero]
  have ht : (∑ k, t k) = (sqNorm (spinLaw b Q M mass g) (wave 0)).toReal := by
    rw [Finset.sum_eq_single (0 : Fin 4 → Fin s)]
    · dsimp only [t]
      rw [hj, hw]
      have hF : aliasF s 0 0 = 1 := by simp [aliasF, aliasMomentum, aliasFactor]
      rw [hF]
      simp only [one_pow, one_mul]
      have ho₀ : omegaSymbol (torusMomentum (0 : TorusSite (s * N))) = 0 := by
        simp [omegaSymbol, torusMomentum, ZMod.val_zero]
      rw [ho₀, zero_div, sub_zero, one_pow, one_mul]
      have e : levelSide Q b M 0 = s * N := covariance_levelSide_split b Q M m hM
      exact zero_wave_side_congr e.symm mass g
    · intro k _ hk
      simp only [t, hj, aliasF_zero_offcenter hk, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have he := exports_alias_variance_bounds hChain hp hg ho hb hm hM hMom j
  change (s : ℝ)⁻¹ ^ 2 * (∑ k, t k) ≤ _ ∧ _ ≤ (s : ℝ)⁻¹ ^ 2 * (∑ k, t k) + 3 at he
  rwa [ht, show (s : ℝ) = (b : ℝ) ^ m from Nat.cast_pow _ _] at he

/-- A terminal variance bound propagates to all zero modes before the stop,
with the reciprocal scheduled mass (paper line 2627). -/
public theorem exports_zero_wave_stop_bound (hChain : LevelLawChain.Stmt)
    (hp : GaussianReference.planeWave.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g θ K : ℝ} (hg : 0 < g) (hθ : θ ≤ 1)
    (s : Stop b θ M) {m : ℕ} (hm : m ≤ s.n)
    (hMom : SubGaussianMoments b Q M C mass g s.n)
    (hK : (sqNorm (levelLaw b Q M mass g s.n) (wave 0)).toReal ≤ K) :
    (sqNorm (spinLaw b Q M mass g) (wave 0)).toReal ≤ K * ((b : ℝ) ^ s.n) ^ 2 ∧
    (sqNorm (levelLaw b Q M mass g m) (wave 0)).toReal ≤ (K + 3) / s.sched m := by
  let V := (sqNorm (spinLaw b Q M mass g) (wave 0)).toReal
  let Z (j : ℕ) := (sqNorm (levelLaw b Q M mass g j) (wave 0)).toReal
  let S (j : ℕ) := ((b : ℝ) ^ j) ^ 2
  have hS (j : ℕ) : 0 < S j := by
    have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
    exact sq_pos_of_pos (pow_pos hb _)
  have h₀ (j : ℕ) (hj : j ≤ s.n) : (S j)⁻¹ * V ≤ Z j ∧ Z j ≤ (S j)⁻¹ * V + 3 := by
    simpa only [V, Z, S, inv_pow] using
      exports_zero_wave_alias hChain hp hg s.odd_b s.three_le_b hj (hj.trans s.n_le) hMom
  have hV : V ≤ K * S s.n := by
    have hn : V / S s.n ≤ K := by
      rw [div_eq_inv_mul]
      exact ((h₀ s.n le_rfl).1.trans hK)
    exact (div_le_iff₀ (hS _)).mp hn
  refine ⟨hV, (h₀ m hm).2.trans ?_⟩
  have hmass (j : ℕ) : s.sched j = S j * s.sched 0 := exports_sched_eq_scale s j
  have hsm : s.sched m ≤ s.θ' := by
    have hSS : S m ≤ S s.n := by
      dsimp only [S]
      gcongr
      exact_mod_cast NeZero.pos b
    rw [← s.sched_n, hmass m, hmass s.n]
    exact mul_le_mul_of_nonneg_right hSS (s.sched_pos 0).le
  have hratio : (S m)⁻¹ * s.sched m * S s.n = s.θ' := by
    rw [hmass m, ← mul_assoc, inv_mul_cancel₀ (hS _).ne', one_mul, mul_comm, ← hmass, s.sched_n]
  have hK₀ : 0 ≤ K := ENNReal.toReal_nonneg.trans hK
  apply (le_div_iff₀ (s.sched_pos m)).mpr
  calc
    _ ≤ ((S m)⁻¹ * (K * S s.n) + 3) * s.sched m :=
      mul_le_mul_of_nonneg_right
        (add_le_add_left (mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr (hS _).le)) 3)
        (s.sched_pos m).le
    _ = K * s.θ' + 3 * s.sched m := by rw [← hratio]; ring
    _ ≤ K + 3 := by
      have ht := s.upper.trans hθ
      nlinarith only [mul_le_mul_of_nonneg_left ht hK₀, hsm, ht]

end Phi44.Proofs
