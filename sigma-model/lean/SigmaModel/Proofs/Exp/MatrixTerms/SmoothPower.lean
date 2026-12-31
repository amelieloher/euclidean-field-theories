module

public import SigmaModel.Proofs.Bg.Gauss.Jets.Products
public import SigmaModel.Proofs.Obs.Jets.JetCalculus
public import SigmaModel.Proofs.Exp.LogSmooth.Series

/-!
# Differentiating the ordinary matrix power series (L1608–L1634)

For a fixed rotation pullback, a positive rescaling of the parameters makes
the positive-order jets of the insertion matrix small. Its zeroth-order row
sum is already small. The factorial jet norm is multiplicative, so the power
series has locally summable derivatives through order eight.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open Classical Filter
open scoped Topology Matrix

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

private theorem jetNorm_const (r : ℕ) (z : E) (a : ℝ) :
    Bg.jetNorm r (fun _ : E => a) z = |a| := by
  unfold Bg.jetNorm Bg.jetNormOver
  rw [Finset.sum_eq_single 0]
  · simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  · intro k _ hk
    rw [iteratedFDeriv_const_of_ne hk]
    simp
  · simp

theorem jetNorm_sum {J : Type*} (r : ℕ) (z : E) (S : Finset J) (f : J → E → ℝ)
    (hf : ∀ j ∈ S, ContDiffAt ℝ r (f j) z) :
    Bg.jetNorm r (fun v => ∑ j ∈ S, f j v) z ≤ ∑ j ∈ S, Bg.jetNorm r (f j) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [jetNorm_const]
  | insert j S hj ih =>
    simp_rw [Finset.sum_insert hj]
    have h := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (Bg.JetNormAdd.proof r _ _ z (hf j (Finset.mem_insert_self _ _))
      (ContDiffAt.sum fun i hi => h i hi)).trans (add_le_add_right (ih h) _)

/-- A pointwise bound for the absolute row sums of matrix-entry jets. -/
structure RowJet (r : ℕ) (z : E) (F : E → Matrix I I ℝ) (a : ℝ) : Prop where
  smooth : ∀ i j, ContDiffAt ℝ r (fun v => F v i j) z
  row : ∀ i, ∑ j, Bg.jetNorm r (fun v => F v i j) z ≤ a

theorem RowJet.mul {r : ℕ} {z : E} {F G : E → Matrix I I ℝ} {a b : ℝ}
    (hf : RowJet r z F a) (hg : RowJet r z G b) :
    RowJet r z (fun v => F v * G v) (a * b) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (hf.smooth i k).mul (hg.smooth k j)
  calc
    _ ≤ ∑ j, ∑ k, Bg.jetNorm r (fun v => F v i k * G v k j) z := by
      apply Finset.sum_le_sum
      intro j _
      simp only [Matrix.mul_apply]
      exact jetNorm_sum r z _ _ (fun k _ => (hf.smooth i k).mul (hg.smooth k j))
    _ ≤ ∑ j, ∑ k, Bg.jetNorm r (fun v => F v i k) z *
        Bg.jetNorm r (fun v => G v k j) z := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        Bg.JetNormMul.proof r _ _ z (hf.smooth i k) (hg.smooth k j)
    _ = ∑ k, Bg.jetNorm r (fun v => F v i k) z *
        ∑ j, Bg.jetNorm r (fun v => G v k j) z := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ k, Bg.jetNorm r (fun v => F v i k) z * b := by
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hg.row k) (Bg.JetNormNonneg.proof _ _ _)
    _ = _ * b := by rw [Finset.sum_mul]
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hf.row i)
      ((Finset.sum_nonneg fun j _ => Bg.JetNormNonneg.proof _ _ _).trans (hg.row i))

theorem RowJet.one [DecidableEq I] (r : ℕ) (z : E) :
    RowJet r z (fun _ => (1 : Matrix I I ℝ)) 1 := by
  refine ⟨fun _ _ => contDiffAt_const, fun i => ?_⟩
  simp [jetNorm_const, Matrix.one_apply, apply_ite abs]

theorem RowJet.pow [DecidableEq I] {r : ℕ} {z : E} {F : E → Matrix I I ℝ} {a : ℝ}
    (h : RowJet r z F a) (k : ℕ) : RowJet r z (fun v => F v ^ k) (a ^ k) := by
  induction k with
  | zero => simpa using RowJet.one (I := I) r z
  | succ k ih => simpa only [pow_succ] using ih.mul h

omit [NormedSpace ℝ E] in
private theorem continuousAt_finset_sum {J : Type*} (S : Finset J) (f : J → E → ℝ) (z : E)
    (h : ∀ j ∈ S, ContinuousAt (f j) z) : ContinuousAt (fun v => ∑ j ∈ S, f j v) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : E => (0 : ℝ)) z)
  | insert j S hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem jetNorm_continuousAt (r : ℕ) (f : E → ℝ) (z : E)
    (hf : ContDiffAt ℝ r f z) : ContinuousAt (fun v => Bg.jetNorm r f v) z := by
  unfold Bg.jetNorm Bg.jetNormOver
  apply continuousAt_finset_sum
  intro k hk
  have hk' : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact continuousAt_const.mul ((hf.continuousAt_iteratedFDeriv (by exact_mod_cast hk')).norm)

theorem RowJet.eventually {r : ℕ} {z : E} {F : E → Matrix I I ℝ} {a b : ℝ}
    (h : RowJet r z F a) (hab : a < b) : ∀ᶠ v in 𝓝 z, RowJet r v F b := by
  have hs : ∀ᶠ v in 𝓝 z, ∀ i j, ContDiffAt ℝ r (fun w => F w i j) v := by
    simp only [Filter.eventually_all]
    intro i j
    exact (h.smooth i j).eventually (by simp)
  have hr : ∀ᶠ v in 𝓝 z,
      ∀ i, ∑ j, Bg.jetNorm r (fun w => F w i j) v ≤ b := by
    rw [Filter.eventually_all]
    intro i
    have hf : ContinuousAt (fun v => ∑ j, Bg.jetNorm r (fun w => F w i j) v) z :=
      continuousAt_finset_sum _ _ _ fun j _ => jetNorm_continuousAt r _ z (h.smooth i j)
    exact (hf.eventually_lt (g := fun _ => b) continuousAt_const ((h.row i).trans_lt hab)).mono
      fun _ hv => hv.le
  exact (hs.and hr).mono fun v hv => ⟨hv.1, hv.2⟩

/-- Scaling the parameter weights every homogeneous derivative by the corresponding power. -/
theorem jetNorm_scaled (r : ℕ) (f : E → ℝ) (hf : ContDiffAt ℝ r f 0) (a : ℝ) :
    Bg.jetNorm r (fun v => f (a • v)) 0 =
      ∑ k ∈ Finset.range (r + 1),
        ((k.factorial : ℝ)⁻¹) * (|a| ^ k * ‖iteratedFDeriv ℝ k f 0‖) := by
  unfold Bg.jetNorm Bg.jetNormOver
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have he : iteratedFDeriv ℝ k (fun v => f (a • v)) 0 =
      a ^ k • iteratedFDeriv ℝ k f 0 := by
    ext v
    exact ObsJets.iterated_smul_precomp a (hf.of_le (by exact_mod_cast hk')) v
  rw [he, norm_smul, Real.norm_eq_abs, abs_pow]

private theorem continuousAt_jetNorm_scaled (r : ℕ) (f : E → ℝ)
    (hf : ContDiffAt ℝ r f 0) :
    ContinuousAt (fun a : ℝ => Bg.jetNorm r (fun v => f (a • v)) 0) 0 := by
  simp_rw [jetNorm_scaled r f hf]
  apply continuousAt_finset_sum
  intro k hk
  exact continuousAt_const.mul ((continuous_abs.continuousAt.pow _).mul continuousAt_const)

/-- Some positive parameter scaling makes all the row jets small at the base point. -/
theorem rescale_small_row (r : ℕ) (F : E → Matrix I I ℝ)
    (hF : ∀ i j, ContDiffAt ℝ r (fun v => F v i j) 0)
    (hval : ∀ i, ∑ j, |F 0 i j| ≤ 1 / 8) :
    ∃ a : ℝ, 0 < a ∧ RowJet r (0 : E) (fun v => F (a • v)) (1 / 4) := by
  have hrows : ∀ᶠ a : ℝ in 𝓝 0,
      ∀ i, ∑ j, Bg.jetNorm r (fun v => F (a • v) i j) 0 ≤ 1 / 4 := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun a : ℝ => ∑ j, Bg.jetNorm r (fun v => F (a • v) i j) 0) 0 :=
      continuousAt_finset_sum (Finset.univ : Finset I)
        (fun j a => Bg.jetNorm r (fun v : E => F (a • v) i j) 0) 0
        (fun j _ => continuousAt_jetNorm_scaled r (fun v : E => F v i j) (hF i j))
    have hv : (∑ j, Bg.jetNorm r (fun v : E => F ((0 : ℝ) • v) i j) 0) < 1 / 4 := by
      simp only [zero_smul, jetNorm_const]
      exact (hval i).trans_lt (by norm_num)
    exact (hc.eventually_lt (g := fun _ => (1 / 4 : ℝ)) continuousAt_const hv).mono
      fun _ ha => ha.le
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hrows
  let a := δ / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hdist : dist a 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ha]
    dsimp [a]
    linarith
  refine ⟨a, ha, ⟨?_, hδ' hdist⟩⟩
  intro i j
  have hf : ContDiffAt ℝ r (fun v => F v i j) (a • (0 : E)) := by
    simpa only [smul_zero] using hF i j
  exact hf.comp 0 (contDiffAt_id.const_smul a)

/-- Any smooth finite matrix family has a finite row-jet budget near the expansion point. -/
theorem rowJet_bdd_near (r : ℕ) (F : E → Matrix I I ℝ)
    (hF : ∀ i j, ContDiffAt ℝ r (fun v => F v i j) 0) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ z in 𝓝 (0 : E), RowJet r z F a := by
  let a : ℝ := ∑ i, ∑ j, Bg.jetNorm r (fun v => F v i j) 0
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Bg.JetNormNonneg.proof _ _ _
  have h : RowJet r (0 : E) F a := by
    refine ⟨hF, fun i => ?_⟩
    unfold a
    exact Finset.single_le_sum
      (f := fun l : I => ∑ j : I, Bg.jetNorm r (fun v : E => F v l j) 0)
      (fun l _ => Finset.sum_nonneg fun j _ => Bg.JetNormNonneg.proof _ _ _)
      (Finset.mem_univ i)
  exact ⟨a + 1, by linarith, h.eventually (by linarith)⟩

/-- A locally summable series whose derivatives may be taken termwise at zero. -/
structure SeriesAt (r : ℕ) (f : ℕ → E → ℝ) : Prop where
  smooth : ContDiffAt ℝ r (fun v => ∑' j, f j v) 0
  terms : ∀ j, ContDiffAt ℝ r (f j) 0
  localSum : ∀ᶠ v in 𝓝 (0 : E), Summable (fun j => f j v)
  derivatives : ∀ k ≤ r, ∀ v : Fin k → E,
    HasSum (fun j => iteratedFDeriv ℝ k (f j) 0 v)
      (iteratedFDeriv ℝ k (fun w => ∑' j, f j w) 0 v)

theorem SeriesAt.of_ball {r : ℕ} {R : ℝ} {f : ℕ → E → ℝ} {b : ℕ → ℝ}
    (hR : 0 < R) (hb : Summable b)
    (hf : ∀ i z, z ∈ Metric.ball (0 : E) R → ContDiffAt ℝ r (f i) z)
    (hbound : ∀ k ≤ r, ∀ i z, z ∈ Metric.ball (0 : E) R →
      ‖iteratedFDeriv ℝ k (f i) z‖ ≤ b i) : SeriesAt r f := by
  obtain ⟨hs, he, hsum⟩ := LogSmooth.series_on_ball hR hb hf hbound
  refine ⟨hs, fun i => hf i 0 (Metric.mem_ball_self hR), ?_, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : E) hR] with z hz
    apply Summable.of_norm_bounded hb
    intro i
    simpa only [norm_iteratedFDeriv_zero] using hbound 0 (Nat.zero_le _) i z hz
  · intro k hk v
    rw [he k hk]
    exact ContinuousMultilinearMap.hasSum_eval (hsum k hk).hasSum v

/-- A nonzero linear rescaling preserves termwise derivatives of the series. -/
theorem SeriesAt.of_scaled {r : ℕ} {f : ℕ → E → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ j, ContDiffAt ℝ r (f j) 0)
    (h : SeriesAt r (fun j v => f j (a • v))) : SeriesAt r f := by
  let g := fun v : E => ∑' j, f j (a • v)
  have he : (fun v : E => ∑' j, f j v) = fun v => g (a⁻¹ • v) := by
    funext v
    simp [g, smul_smul, ha.ne']
  have hsm : ContDiffAt ℝ r (fun v => ∑' j, f j v) 0 := by
    rw [he]
    have hg : ContDiffAt ℝ r g (a⁻¹ • (0 : E)) := by simpa [g] using h.smooth
    exact hg.comp 0 (contDiffAt_id.const_smul a⁻¹)
  refine ⟨hsm, hf, ?_, ?_⟩
  · have ht : Tendsto (fun v : E => a⁻¹ • v) (𝓝 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun v : E => a⁻¹ • v) 0 := continuousAt_id.const_smul _
      simpa only [smul_zero] using hcont.tendsto
    exact (ht.eventually h.localSum).mono fun v hv => by
      simpa [smul_smul, ha.ne'] using hv
  · intro k hk v
    have hs := h.derivatives k hk v
    have ht (j : ℕ) := ObsJets.iterated_smul_precomp a
      ((hf j).of_le (by exact_mod_cast hk)) v
    have hval := ObsJets.iterated_smul_precomp (f := fun w => ∑' j, f j w) a
      (hsm.of_le (by exact_mod_cast hk)) v
    rw [hval] at hs
    simp_rw [ht, smul_eq_mul] at hs
    have hm := hs.mul_left ((a ^ k)⁻¹)
    simpa only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k ha.ne'), one_mul] using hm

theorem RowJet.weighted {r : ℕ} {z : E} {F : E → Matrix I I ℝ} {a : ℝ}
    (h : RowJet r z F a) (x : I) (w : I → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ y, |w y| ≤ M) :
    ContDiffAt ℝ r (fun v => ∑ y, w y * F v x y) z ∧
      Bg.jetNorm r (fun v => ∑ y, w y * F v x y) z ≤ M * a := by
  have hs (y : I) : ContDiffAt ℝ r (fun v => w y * F v x y) z :=
    contDiffAt_const.mul (h.smooth x y)
  refine ⟨ContDiffAt.sum fun y _ => hs y, (jetNorm_sum r z _ _ (fun y _ => hs y)).trans ?_⟩
  calc
    _ ≤ ∑ y, M * Bg.jetNorm r (fun v => F v x y) z := by
      apply Finset.sum_le_sum
      intro y _
      refine (Bg.JetNormMul.proof r (fun _ => w y) _ z contDiffAt_const
        (h.smooth x y)).trans ?_
      rw [jetNorm_const]
      exact mul_le_mul_of_nonneg_right (hw y) (Bg.JetNormNonneg.proof _ _ _)
    _ = M * ∑ y, Bg.jetNorm r (fun v => F v x y) z := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.row x) hM

/-- A scalar readout of a matrix power series has locally summable derivatives.
Only the insertion matrix needs a small value row sum. -/
theorem matrixPower_series [DecidableEq I] (r : ℕ) (F A B : E → Matrix I I ℝ)
    (hF : ∀ i j, ContDiffAt ℝ r (fun v => F v i j) 0)
    (hA : ∀ i j, ContDiffAt ℝ r (fun v => A v i j) 0)
    (hB : ∀ i j, ContDiffAt ℝ r (fun v => B v i j) 0)
    (hval : ∀ i, ∑ j, |F 0 i j| ≤ 1 / 8)
    (x : I) (w : I → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ y, |w y| ≤ M)
    (c : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ j, |c j| ≤ C) :
    SeriesAt r (fun j v => c j * ∑ y, w y * (A v * F v ^ j * B v) x y) := by
  obtain ⟨lam, hlam, hFs⟩ := rescale_small_row r F hF hval
  let As := fun v : E => A (lam • v)
  let Bs := fun v : E => B (lam • v)
  let Fs := fun v : E => F (lam • v)
  have hAs (i j : I) : ContDiffAt ℝ r (fun v => As v i j) 0 := by
    have h : ContDiffAt ℝ r (fun v => A v i j) (lam • (0 : E)) := by simpa using hA i j
    exact h.comp 0 (contDiffAt_id.const_smul lam)
  have hBs (i j : I) : ContDiffAt ℝ r (fun v => Bs v i j) 0 := by
    have h : ContDiffAt ℝ r (fun v => B v i j) (lam • (0 : E)) := by simpa using hB i j
    exact h.comp 0 (contDiffAt_id.const_smul lam)
  obtain ⟨a, ha, ha'⟩ := rowJet_bdd_near r As hAs
  obtain ⟨b, hb, hb'⟩ := rowJet_bdd_near r Bs hBs
  obtain ⟨R, hR, hnear⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hFs.eventually (show (1 / 4 : ℝ) < 1 / 2 by norm_num)).and (ha'.and hb'))
  let f (j : ℕ) (v : E) := c j * ∑ y, w y * (As v * Fs v ^ j * Bs v) x y
  have hjet (j : ℕ) (v : E) (hv : v ∈ Metric.ball 0 R) :
      ContDiffAt ℝ r (f j) v ∧ Bg.jetNorm r (f j) v ≤ C * (M * (a * (1 / 2 : ℝ) ^ j * b)) := by
    obtain ⟨hFv, hAv, hBv⟩ := hnear v hv
    have hP := (hAv.mul (hFv.pow j)).mul hBv
    obtain ⟨hs, hm⟩ := hP.weighted x w M hM hw
    refine ⟨contDiffAt_const.mul hs, ?_⟩
    unfold f
    refine (Bg.JetNormMul.proof r (fun _ => c j) _ v contDiffAt_const hs).trans ?_
    rw [jetNorm_const]
    exact mul_le_mul (hc j) hm (Bg.JetNormNonneg.proof _ _ _) hC
  let d (j : ℕ) := (r.factorial : ℝ) * (C * M * a * b) * (1 / 2 : ℝ) ^ j
  have hd : Summable d :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)).mul_left _
  have hBnd (k : ℕ) (hk : k ≤ r) (i : ℕ) (v : E) (hv : v ∈ Metric.ball 0 R) :
      ‖iteratedFDeriv ℝ k (f i) v‖ ≤ d i := by
    have h := (hjet i v hv).2
    refine (ObsJets.norm_iterated_le_jet hk _ _).trans ?_
    calc
      _ ≤ (r.factorial : ℝ) * (C * (M * (a * (1 / 2 : ℝ) ^ i * b))) :=
        mul_le_mul (by exact_mod_cast Nat.factorial_le hk) h
          (Bg.JetNormNonneg.proof _ _ _) (by positivity)
      _ = _ := by dsimp [d]; ring
  have hs := SeriesAt.of_ball hR hd (fun i v hv => (hjet i v hv).1) hBnd
  apply SeriesAt.of_scaled hlam _ hs
  intro j
  let g := fun v => c j * ∑ y, w y * (A v * F v ^ j * B v) x y
  have hg : g = fun v => f j (lam⁻¹ • v) := by
    funext v
    simp [g, f, As, Bs, Fs, smul_smul, hlam.ne']
  change ContDiffAt ℝ r g 0
  rw [hg]
  have hf : ContDiffAt ℝ r (f j) (lam⁻¹ • (0 : E)) := by
    simpa only [smul_zero] using (hjet j 0 (Metric.mem_ball_self hR)).1
  exact hf.comp 0 (contDiffAt_id.const_smul lam⁻¹)

theorem SeriesAt.add {r : ℕ} {f g : ℕ → E → ℝ} (hf : SeriesAt r f)
    (hg : SeriesAt r g) : SeriesAt r (fun j v => f j v + g j v) := by
  have he : (fun v => ∑' j, (f j v + g j v)) =ᶠ[𝓝 (0 : E)]
      fun v => (∑' j, f j v) + ∑' j, g j v :=
    (hf.localSum.and hg.localSum).mono fun _ h => h.1.tsum_add h.2
  refine ⟨(hf.smooth.add hg.smooth).congr_of_eventuallyEq he,
    fun j => (hf.terms j).add (hg.terms j),
    (hf.localSum.and hg.localSum).mono (fun _ h => h.1.add h.2), ?_⟩
  intro k hk v
  have ht (j : ℕ) :
      iteratedFDeriv ℝ k (fun w => f j w + g j w) 0 v =
      iteratedFDeriv ℝ k (f j) 0 v + iteratedFDeriv ℝ k (g j) 0 v := by
    change iteratedFDeriv ℝ k (f j + g j) 0 v = _
    rw [iteratedFDeriv_add_apply ((hf.terms j).of_le (by exact_mod_cast hk))
      ((hg.terms j).of_le (by exact_mod_cast hk)), add_apply]
  simp_rw [ht]
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  change HasSum _ (iteratedFDeriv ℝ k
    ((fun v => ∑' j, f j v) + fun v => ∑' j, g j v) 0 v)
  rw [iteratedFDeriv_add_apply (hf.smooth.of_le (by exact_mod_cast hk))
    (hg.smooth.of_le (by exact_mod_cast hk)), add_apply]
  exact (hf.derivatives k hk v).add (hg.derivatives k hk v)

theorem SeriesAt.const_mul {r : ℕ} {f : ℕ → E → ℝ} (hf : SeriesAt r f) (c : ℝ) :
    SeriesAt r (fun j v => c * f j v) := by
  have he : (fun v => ∑' j, c * f j v) = fun v => c * ∑' j, f j v := by
    funext v
    rw [tsum_mul_left]
  refine ⟨by rw [he]; exact contDiffAt_const.mul hf.smooth,
    fun j => contDiffAt_const.mul (hf.terms j),
    hf.localSum.mono (fun _ h => h.mul_left c), ?_⟩
  intro k hk v
  have ht (j : ℕ) :
      iteratedFDeriv ℝ k (fun w => c * f j w) 0 v = c * iteratedFDeriv ℝ k (f j) 0 v := by
    change iteratedFDeriv ℝ k (fun w => c • f j w) 0 v = _
    rw [iteratedFDeriv_const_smul_apply' ((hf.terms j).of_le (by exact_mod_cast hk))]
    rfl
  simp_rw [ht]
  rw [he]
  change HasSum _ (iteratedFDeriv ℝ k (fun v => c • ∑' j, f j v) 0 v)
  rw [iteratedFDeriv_const_smul_apply' (hf.smooth.of_le (by exact_mod_cast hk))]
  exact (hf.derivatives k hk v).mul_left c

theorem SeriesAt.sub {r : ℕ} {f g : ℕ → E → ℝ} (hf : SeriesAt r f)
    (hg : SeriesAt r g) : SeriesAt r (fun j v => f j v - g j v) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem SeriesAt.sum {J : Type*} {r : ℕ} (S : Finset J) (f : J → ℕ → E → ℝ)
    (hf : ∀ i ∈ S, SeriesAt r (f i)) : SeriesAt r (fun j v => ∑ i ∈ S, f i j v) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨by simpa only [tsum_zero] using contDiffAt_const, fun _ => contDiffAt_const, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun _ => summable_zero
    · intro k hk v
      by_cases h : k = 0
      · subst k
        simp
      · rw [iteratedFDeriv_const_of_ne h]
        simp
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end SigmaModel.ExpMatrixTerms


