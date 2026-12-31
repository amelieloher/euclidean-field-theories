module

public import SigmaModel.Statements.Spin.Prediction
public import SigmaModel.Proofs.Spin.Contraction.HarmonicEquivariance
public import SigmaModel.Proofs.Spin.Linear.Row
public import SigmaModel.Proofs.Spin.Contraction.Seminorms
public import SigmaModel.Proofs.Spin.Contraction.HarmonicBounds

/-!
# Elementary prediction estimates
L3385–L3416 and L3522–L3533. Alignment, the depth-zero row, and
the fixed-centre seminorm.
-/

public section

open scoped ENNReal
namespace SigmaModel.SpinPredictionBounds

open Bg SpinContraction

theorem size_one_le {S : Finset Lattice} {n : ℕ} (o : S) (b J : ℝ) (q : Config S n) :
    1 ≤ spinSize o b J q := le_self_add

theorem size_finite {S : Finset Lattice} {n : ℕ} (o : S) (b J : ℝ) (q : Config S n) :
    spinSize o b J q ≠ ⊤ := by
  unfold spinSize
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, iSup_ne_top fun _ => ENNReal.ofReal_ne_top⟩

theorem semi_read {S : Finset Lattice} {n m : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (o : S) (b J : ℝ)
    (f : (S → Amb n) → E) (q : Config S n) (hq : spinGood b 3 q)
    (u : S → Amb n) (hu : SpinVelocity o b q u) :
    ENNReal.ofReal ‖fderiv ℝ f (ambientConfig q) u‖ ≤
      spinSemi o b J m f * spinSize o b J q ^ m := by
  apply (ENNReal.div_le_iff (pow_ne_zero m
    (ne_of_gt (zero_lt_one.trans_le (size_one_le o b J q))))
    (ENNReal.pow_ne_top (size_finite o b J q))).1
  exact le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le u (le_iSup_of_le hu le_rfl)))

theorem semi_read_real {S : Finset Lattice} {n m : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {o : S} {b J K : ℝ}
    {f : (S → Amb n) → E} (hK : 0 ≤ K) (h : spinSemi o b J m f ≤ ENNReal.ofReal K)
    (q : Config S n) (hq : spinGood b 3 q) (u : S → Amb n) (hu : SpinVelocity o b q u) :
    ‖fderiv ℝ f (ambientConfig q) u‖ ≤ K * (spinSize o b J q).toReal ^ m := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
  rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (size_finite o b J q)]
  exact (semi_read (m := m) o b J f q hq u hu).trans (mul_le_mul_left h _)

theorem semi_mono_size {S : Finset Lattice} {n m : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b J : ℝ} (hb : 0 < spinNoise b)
    (hJ : 1 ≤ J) (o : S) (f : (S → Amb n) → E) :
    spinSemi o b 1 m f ≤ spinSemi o b J m f := by
  have hs (q : Config S n) : spinSize o b J q ≤ spinSize o b 1 q := by
    unfold spinSize
    refine add_le_add le_rfl (iSup_mono fun y => ENNReal.ofReal_le_ofReal ?_)
    simp only [one_mul]
    apply div_le_div_of_nonneg_left (norm_nonneg _) ?_ ?_
    · have hdist : 0 < euclNorm (y.1.1 - o.1) := by
        have h := ObsTorus.euclNorm_nonneg (y.1.1 - o.1)
        by_contra! hz
        have hz' := le_antisymm hz h
        apply y.2
        apply Subtype.ext
        apply sub_eq_zero.mp
        funext i
        have hc := ObsTorus.coord_abs_le (y.1.1 - o.1) i
        rw [hz', abs_le] at hc
        exact_mod_cast (le_antisymm hc.2 (by linarith [hc.1]) : ((y.1.1 - o.1) i : ℝ) = 0)
      positivity
    · nlinarith only [mul_nonneg hb.le (sq_nonneg (euclNorm (y.1.1 - o.1))),
        mul_nonneg (sub_nonneg.mpr hJ)
          (mul_nonneg hb.le (sq_nonneg (euclNorm (y.1.1 - o.1))))]
  unfold spinSemi
  refine iSup_mono fun q => iSup_mono fun hq => iSup_mono fun u => iSup_mono fun hu => ?_
  exact ENNReal.div_le_div_left (pow_le_pow_left' (hs q) m) _

theorem aligned_linear {I : Type} [Fintype I] {n l : ℕ} (p : I → ℝ)
    (hm : ∑ x, p x = 1) (e : Sph n) :
    spinLinear l p (fun _ => (e : Amb n)) = harmonic l e := by
  unfold spinLinear
  rw [← Finset.sum_smul, hm, one_smul]
  norm_num [selector]

theorem base_sharp {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    {b : ℕ → ℝ} (k : ℕ) (x : Lattice) (o : spinPredWindow g b k 0 x)
    (ho : o.1 = x) (y : spinPredWindow g b k 0 x) :
    spinSharp o (spinRadius 1 (b k)) (predChain g C k 0 x) y =
      if y = o then 1 else 0 := by
  classical
  have he (z : spinPredWindow g b k 0 x) :
      (if euclNorm (z.1 - o.1) ≤ (spinRadius 1 (b k) : ℝ) / 10 then
        predChain g C k 0 x z.1 else 0) = if z = o then 1 else 0 := by
    by_cases hz : z = o
    · subst z
      simp [predChain, kerOne, ho, euclNorm]; positivity
    · have hzx : x ≠ z.1 := fun h => hz (Subtype.ext (h.symm.trans ho.symm))
      simp [predChain, kerOne, hzx, hz]
  have hm : (∑' z, predChain g C k 0 x z) = 1 := by
    simp [predChain, kerOne, eq_comm (a := x)]
  unfold spinSharp
  simp [he, hm]

theorem base_linear {n l k : ℕ} {g : ℕ → StepGrid}
    {C : ℕ → Lattice → Lattice → ℝ} {b : ℕ → ℝ} (x : Lattice)
    (o : spinPredWindow g b k 0 x) (ho : o.1 = x)
    (q : Config (spinPredWindow g b k 0 x) n) :
    spinPredLinear l g C b k 0 x o (ambientConfig q) = harmonic l (q o) := by
  classical
  have hrow : spinSharp o (spinRadius 1 (b k)) (predChain g C k 0 x) =
      fun y => if y = o then 1 else 0 :=
    funext fun y => base_sharp k x o ho y
  change spinLinear l (spinSharp o (spinRadius 1 (b k)) (predChain g C k 0 x))
    (ambientConfig q) = _
  rw [hrow]
  unfold spinLinear
  have h : (∑ y : spinPredWindow g b k 0 x, (if y = o then (1 : ℝ) else 0) •
      ambientConfig q y) = (q o : Amb n) := by
    simp [ite_smul, ambientConfig]
  change selector ‖∑ y : spinPredWindow g b k 0 x, (if y = o then (1 : ℝ) else 0) •
      ambientConfig q y‖ • harmonic l
      (∑ y : spinPredWindow g b k 0 x, (if y = o then (1 : ℝ) else 0) • ambientConfig q y) = _
  rw [h]
  norm_num [selector]

theorem cutoff_rotation {S : Finset Lattice} {n : ℕ} (b : ℝ)
    (q : Config S n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) :
    spinChordCutoff (descendingCutoff 1 2) b (ambientConfig (rotConfig R q)) =
      spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) := by
  unfold spinChordCutoff
  apply Finset.prod_congr rfl
  intro e _
  change descendingCutoff 1 2 (‖R (q e.2) - R (q e.1)‖ / _) = _
  rw [← map_sub, R.norm_map]
  rfl

theorem cutoff_bad {S : Finset Lattice} {n : ℕ} {b : ℝ} (hb : 1 < b)
    (q : Config S n) (h : ¬ spinGood b 3 q) :
    spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) = 0 := by
  classical
  unfold spinGood at h
  push Not at h
  obtain ⟨e, he, h⟩ := h
  have hp : 0 < spinNoise b * Real.log b ^ 2 := by
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.2 (by linarith))) (pow_pos (Real.log_pos hb) _)
  unfold spinChordCutoff
  apply Finset.prod_eq_zero he
  have hc : 2 ≤ ‖(q e.2 : Amb n) - q e.1‖ / (spinNoise b * Real.log b ^ 2) :=
    (le_div_iff₀ hp).2 (by nlinarith)
  change 1 - Real.smoothTransition
    ((‖(q e.2 : Amb n) - q e.1‖ / (spinNoise b * Real.log b ^ 2) - 1) / (2 - 1)) = 0
  rw [Real.smoothTransition.one_of_one_le (by norm_num; linarith)]
  norm_num

theorem cutoff_aligned {S : Finset Lattice} {n : ℕ} (b : ℝ) (e : Sph n) :
    spinChordCutoff (descendingCutoff 1 2) b (fun _ : S => (e : Amb n)) = 1 := by
  unfold spinChordCutoff
  apply Finset.prod_eq_one
  intro y _
  norm_num [descendingCutoff, Real.smoothTransition.zero_of_nonpos]

theorem equiv_add_smul {S : Finset Lattice} {n l : ℕ}
    {F R : (S → Amb n) → Tensor n l} (hF : SpinEquivariant F)
    (hR : SpinEquivariant R) (a : (S → Amb n) → ℝ)
    (ha : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config S n),
      a (ambientConfig (rotConfig g q)) = a (ambientConfig q)) :
    SpinEquivariant (fun q => F q + a q • R q) := by
  constructor
  · intro q
    exact (symTraceless n l).add_mem (hF.1 q) ((symTraceless n l).smul_mem _ (hR.1 q))
  · intro g q
    dsimp only
    rw [ha g q, hF.2 g q, hR.2 g q]
    change _ = tensorRotationIsometry g
      (F (ambientConfig q) + a (ambientConfig q) • R (ambientConfig q))
    rw [map_add, map_smul]
    rfl

end SigmaModel.SpinPredictionBounds
