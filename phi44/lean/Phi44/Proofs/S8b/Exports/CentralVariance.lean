module

public import Phi44.Proofs.S8b.Exports.WaveBounds
import Phi44.Proofs.S1011.Cov.AliasGrid
import Phi44.Proofs.S1011.Cov.AliasMass

/-! Separating the one long-wavelength spin mode from the other aliases,
as required by paper lines 2625 and 2664. -/

namespace Phi44.Proofs

open scoped ENNReal

private theorem alias_fold {s N : ℕ} [NeZero s] [NeZero N] (j : TorusSite N)
    (k : Fin 4 → Fin s) : (foldMomentum (covariance_aliasIndex j k) : TorusSite N) = j := by
  funext i
  rw [foldMomentum, ZMod.cast_eq_val, covariance_aliasIndex_val j k i,
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

/-- Every fine momentum occurs in exactly one alias list, namely the list
at its folded coarse momentum. -/
public theorem exports_aliasIndex_exists {s N : ℕ} [NeZero s] [NeZero N] (p : TorusSite (s * N)) :
    ∃ k : Fin 4 → Fin s, covariance_aliasIndex (foldMomentum p : TorusSite N) k = p := by
  obtain ⟨⟨j, k⟩, h⟩ := (covariance_aliasIndexEquiv s N).surjective p
  rw [covariance_aliasIndexEquiv_apply] at h
  have hj : (foldMomentum p : TorusSite N) = j := h ▸ alias_fold j k
  exact ⟨k, hj.symm ▸ h⟩

private theorem aliasIndex_inj {s N : ℕ} [NeZero s] [NeZero N] (j : TorusSite N) :
    Function.Injective (covariance_aliasIndex (s := s) j) := by
  intro k l h
  rw [← covariance_aliasIndexEquiv_apply, ← covariance_aliasIndexEquiv_apply] at h
  exact congrArg Prod.snd ((covariance_aliasIndexEquiv s N).injective h)

private theorem centered_alias_unique {s N : ℕ} [NeZero s] [NeZero N] {j : TorusSite N}
    (p : TorusSite (s * N)) (k : Fin 4 → Fin s) (hp : (foldMomentum p : TorusSite N) = j)
    (hsmall : (s : ℝ) * momNorm p < Real.pi) (hk : covariance_aliasIndex j k ≠ p) :
    ∃ i, (covariance_aliasIndex j k i).valMinAbs ≠
      ((foldMomentum (covariance_aliasIndex j k) : TorusSite N) i).valMinAbs := by
  have hpc (i : Fin 4) : (p i).valMinAbs = (j i).valMinAbs := by
    by_contra hn
    have hh := exports_offcenter_momNorm_le p ⟨i, by rwa [hp]⟩
    exact hsmall.not_ge hh
  by_contra! h
  apply hk
  funext i
  exact ZMod.valMinAbs_inj.mp ((h i).trans (by rw [alias_fold, hpc]))

/-- The noncentral aliases and the independent noises contribute at most
a constant when the selected fine momentum lies well inside its coarse zone. -/
public theorem exports_wave_central_variance_bound (hChain : LevelLawChain.Stmt)
    (hp : GaussianReference.planeWave.Stmt) (hIR : InfraredBound.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g) (ho : Odd b) (hb : 3 ≤ b)
    (hQ : Even Q) {n m : ℕ} (hm : m ≤ n) (hM : m ≤ M)
    (hMom : SubGaussianMoments b Q M C mass g n)
    (p : TorusSite (b ^ m * levelSide Q b M m))
    (hsmall : ((b : ℝ) ^ m) * momNorm p < Real.pi) :
    (sqNorm (levelLaw b Q M mass g m) (wave (foldMomentum p))).toReal ≤
      ((b : ℝ) ^ m)⁻¹ ^ 2 *
        (sqNorm (torusGibbs (b ^ m * levelSide Q b M m) mass g) (wave p)).toReal + 13 / 4 := by
  classical
  let s := b ^ m
  let N := levelSide Q b M m
  let j : TorusSite N := foldMomentum p
  obtain ⟨k₀, hk₀⟩ := exports_aliasIndex_exists p
  let f (k : Fin 4 → Fin s) := aliasF s (torusMomentum j) k
  let q (k : Fin 4 → Fin s) := covariance_aliasIndex j k
  let G (p : TorusSite (s * N)) := (sqNorm (torusGibbs (s * N) mass g) (wave p)).toReal
  let B (k : Fin 4 → Fin s) := 1 - omegaSymbol (torusMomentum (q k)) / 64
  have hmass : ∑ k, f k ^ 2 = 1 := covariance_aliasF_sq_sum hp ho.pow j
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hL : Even (s * N) := by
    change Even (b ^ m * levelSide Q b M m)
    rw [← covariance_levelSide_split b Q M m hM]
    exact hQ.mul_right _
  have hB (k : Fin 4 → Fin s) : B k ^ 2 ≤ 1 := by
    have hw := exports_omega_bounds (q k)
    have hω : 0 ≤ omegaSymbol (torusMomentum (q k)) :=
      (show 0 ≤ (4 / Real.pi ^ 2) * momNorm (q k) ^ 2 by positivity).trans hw.1
    apply pow_le_one₀ <;> dsimp only [B] <;> linarith only [hω, hw.2.2]
  let T (k : Fin 4 → Fin s) := (s : ℝ)⁻¹ ^ 2 * (f k ^ 2 * B k ^ 2 * G (q k))
  have hT (k : Fin 4 → Fin s) (hk : k ≠ k₀) : T k ≤ f k ^ 2 * (1 / 4) := by
    have hn : q k ≠ p := fun h => hk (aliasIndex_inj j (h.trans hk₀.symm))
    have hgeo : ∃ i, (q k i).valMinAbs ≠ ((foldMomentum (q k) : TorusSite N) i).valMinAbs :=
      centered_alias_unique p k rfl (by exact_mod_cast hsmall) hn
    have hω := exports_offcenter_omega (q k) hgeo
    have hωpos : 0 < omegaSymbol (torusMomentum (q k)) := by
      by_contra! h
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (s : ℝ)) h, hω]
    have hq : q k ≠ 0 := by
      intro hz
      have hh : omegaSymbol (torusMomentum (q k)) = 0 := by
        rw [hz]
        simp [omegaSymbol, torusMomentum, ZMod.val_zero]
      exact hωpos.ne' hh
    have hG := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (exports_wave_infrared hIR (mass := mass) hg hL hq hωpos)
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hωpos.le)] at hG
    have hscale : (s : ℝ)⁻¹ ^ 2 * (omegaSymbol (torusMomentum (q k)))⁻¹ ≤ 1 / 4 := by
      rw [inv_pow, ← mul_inv, one_div]
      exact inv_anti₀ (by norm_num) hω
    calc
      T k = f k ^ 2 * ((s : ℝ)⁻¹ ^ 2 * (B k ^ 2 * G (q k))) := by dsimp only [T]; ring
      _ ≤ f k ^ 2 * ((s : ℝ)⁻¹ ^ 2 * (omegaSymbol (torusMomentum (q k)))⁻¹) := by
        gcongr
        exact (mul_le_of_le_one_left ENNReal.toReal_nonneg (hB k)).trans hG
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (sq_nonneg _)
  have hc : T k₀ ≤ (s : ℝ)⁻¹ ^ 2 * G p := by
    have h₀ : f k₀ ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun k => f k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans_eq hmass
    have hq₀ : q k₀ = p := hk₀
    rw [show T k₀ = (s : ℝ)⁻¹ ^ 2 * (f k₀ ^ 2 * B k₀ ^ 2 * G (q k₀)) from rfl, hq₀]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine mul_le_of_le_one_left ENNReal.toReal_nonneg ?_
    exact (mul_le_of_le_one_right (sq_nonneg _) (hB k₀)).trans h₀
  have hoff : ∑ k ∈ Finset.univ.erase k₀, T k ≤ 1 / 4 := by
    calc
      _ ≤ ∑ k ∈ Finset.univ.erase k₀, f k ^ 2 * (1 / 4) :=
        Finset.sum_le_sum fun k hk => hT k (Finset.mem_erase.mp hk).1
      _ ≤ ∑ k, f k ^ 2 * (1 / 4) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ => by positivity
      _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]
  have h := (exports_alias_variance_bounds hChain hp hg ho hb hm hM hMom j).2
  change _ ≤ (s : ℝ)⁻¹ ^ 2 * (∑ k, f k ^ 2 * B k ^ 2 * G (q k)) + 3 at h
  rw [Finset.mul_sum] at h
  change _ ≤ (∑ k, T k) + 3 at h
  rw [← Finset.sum_erase_add _ T (Finset.mem_univ k₀)] at h
  have hle := h.trans (add_le_add_left (add_le_add hoff hc) 3)
  have he : 1 / 4 + (s : ℝ)⁻¹ ^ 2 * G p + 3 = (s : ℝ)⁻¹ ^ 2 * G p + 13 / 4 := by ring
  simpa only [s, Nat.cast_pow, G] using hle.trans_eq he

end Phi44.Proofs
