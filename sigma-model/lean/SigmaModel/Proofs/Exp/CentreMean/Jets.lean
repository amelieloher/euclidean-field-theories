module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Proofs.Obs.Jets.Chart
public import SigmaModel.Proofs.Loc.ActionDerivative.Jets
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-!
# Finite rotation jets for CentreMean (L1324–L1328, L1341–L1344, L1361)
-/

public section

namespace SigmaModel.ExpCentreMean

open ContinuousLinearMap ObsJets LocDerivative
open scoped Topology

noncomputable section

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Smooth jets through order eight at the origin of the rotation parameters. -/
@[expose] def RotationBound (f : E → F) (a : ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ JetBound 8 f 0 a 1

theorem RotationBound.le {f : E → F} {a b : ℝ} (h : RotationBound f a) (hab : a ≤ b) :
    RotationBound f b :=
  ⟨h.1, fun j hj => (h.2 j hj).trans (by simpa using hab)⟩

theorem RotationBound.add {f g : E → F} {a b : ℝ}
    (hf : RotationBound f a) (hg : RotationBound g b) :
    RotationBound (fun z => f z + g z) (a + b) := by
  refine ⟨hf.1.add hg.1, fun j hj => ?_⟩
  rw [show (fun z => f z + g z) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (by simp))
      (hg.1.contDiffAt.of_le (by simp)), one_pow, mul_one]
  exact (norm_add_le _ _).trans (add_le_add (by simpa using hf.2 j hj)
    (by simpa using hg.2 j hj))

theorem RotationBound.sub {f g : E → F} {a b : ℝ}
    (hf : RotationBound f a) (hg : RotationBound g b) :
    RotationBound (fun z => f z - g z) (a + b) := by
  refine ⟨hf.1.sub hg.1, fun j hj => ?_⟩
  rw [show (fun z => f z - g z) = f - g from rfl,
    iteratedFDeriv_sub_apply (hf.1.contDiffAt.of_le (by simp))
      (hg.1.contDiffAt.of_le (by simp)), one_pow, mul_one]
  exact (norm_sub_le _ _).trans (add_le_add (by simpa using hf.2 j hj)
    (by simpa using hg.2 j hj))

theorem RotationBound.scale {f : E → F} {a : ℝ} (hf : RotationBound f a) (c : ℝ) :
    RotationBound (fun z => c • f z) (|c| * a) :=
  ⟨hf.1.const_smul c, hf.2.const_smul hf.1 c⟩

theorem RotationBound.sum {ι : Type*} {s : Finset ι} {f : ι → E → F} {a : ι → ℝ}
    (h : ∀ k ∈ s, RotationBound (f k) (a k)) :
    RotationBound (fun z => ∑ k ∈ s, f k z) (∑ k ∈ s, a k) :=
  ⟨ContDiff.sum fun k hk => (h k hk).1,
    JetBound.sum (fun k hk => (h k hk).2) (fun k hk => (h k hk).1)⟩

theorem RotationBound.bilinear {f : E → F} {g : E → G} {a b : ℝ}
    (hf : RotationBound f a) (hg : RotationBound g b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (L : F →L[ℝ] G →L[ℝ] H) (hL : ‖L‖ ≤ 1) :
    RotationBound (fun z => L (f z) (g z)) (256 * (a * b)) := by
  refine ⟨(L.contDiff.comp hf.1).clm_apply hg.1, fun j hj => ?_⟩
  simp only [one_pow, mul_one]
  apply (L.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf.1 hg.1 0 (n := j) (by simp) hL).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (a * b) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≤ j := by simpa using (Finset.mem_range.mp hi)
      rw [← mul_assoc]
      gcongr
      · simpa using hf.2 i (hij.trans hj)
      · simpa using hg.2 (j - i) ((Nat.sub_le ..).trans hj)
    _ = (2 : ℝ) ^ j * (a * b) := by
      rw [← Finset.sum_mul]
      congr 1
      simpa [one_add_one_eq_two] using (add_pow (1 : ℝ) 1 j).symm
    _ ≤ 2 ^ 8 * (a * b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg ha hb)
    _ = _ := by norm_num

theorem RotationBound.zero : RotationBound (fun _ : E => (0 : F)) 0 := by
  refine ⟨contDiff_const, fun j _ => ?_⟩
  cases j <;> simp

variable {I : Type*} {m n : ℕ}

private def rotationLinear (A : Fin m → I → Skew n) (x : I) : (Fin m → ℝ) →L[ℝ] SpinEnd n :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (matrixEnd n (A i x))

private theorem rotationLinear_bound (A : Fin m → I → Skew n) (x : I)
    {w : ℝ} (hw : 0 < w)
    (hA : ∀ i v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖)
    (hm : m ≤ 8) : ‖(8 * w)⁻¹ • rotationLinear A x‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro z
    have he (i : Fin m) : ‖matrixEnd n (A i x)‖ ≤ w := by
      apply opNorm_le_bound _ hw.le
      simpa only [matrixEnd_apply] using hA i
    have hz : ‖rotationLinear A x z‖ ≤ (m : ℝ) * (w * ‖z‖) := by
      simp only [rotationLinear, sum_apply, smulRight_apply, proj_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin m, w * ‖z‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, mul_comm w]
          exact mul_le_mul (norm_le_pi_norm z i) (he i) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by simp
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
    apply (mul_le_mul_of_nonneg_left hz (by positivity)).trans
    have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
    calc
      _ ≤ (8 * w)⁻¹ * (8 * (w * ‖z‖)) := by gcongr
      _ = _ := by field_simp

theorem rotatedSpin_smooth (A : Fin m → I → Skew n) (V : Config I n) (x : I) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => (rotateSpins A z V x : Amb n)) := by
  convert rotated_smooth 1 (V x) (rotationLinear A x) using 1
  funext z
  simp [rotateSpins_ambient, rotated, rotationLinear, sum_apply]

theorem rotatedSpin_zero (A : Fin m → I → Skew n) (V : Config I n) (x : I) :
    (rotateSpins A 0 V x : Amb n) = V x := by
  rw [rotateSpins_ambient]
  have h : (∑ j : Fin m, (0 : ℝ) • matrixEnd n (A j x)) = 0 := by
    rw [Finset.sum_eq_zero fun i _ => zero_smul ℝ (matrixEnd n (A i x))]
  change NormedSpace.exp (∑ j : Fin m, (0 : ℝ) • matrixEnd n (A j x)) (V x : Amb n) = V x
  rw [h, NormedSpace.exp_zero]
  rfl

theorem rotatedSpin_displacement (A : Fin m → I → Skew n) (V : Config I n) (x : I)
    {w : ℝ} (hw : 0 < w) (hw' : 8 * w ≤ 1) (hm : m ≤ 8)
    (hA : ∀ i v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) :
    RotationBound (fun z => (rotateSpins A z V x : Amb n) - V x) (8 * w) := by
  let L := (8 * w)⁻¹ • rotationLinear A x
  have hL := rotationLinear_bound A x hw hA hm
  have hw₀ : 0 < 8 * w := by positivity
  have h : RotationBound (displacement (8 * w) (V x) L) 1 :=
    ⟨displacement_smooth _ _ _, fun j _ => by
      simpa using norm_displacement_derivative hw₀ hw' (V x) L hL j⟩
  have he : (fun z => (rotateSpins A z V x : Amb n) - V x) =
      fun z => (8 * w) • displacement (8 * w) (V x) L z := by
    funext z
    have hcancel : (8 * w) * (8 * w)⁻¹ = 1 := mul_inv_cancel₀ hw₀.ne'
    simp only [displacement, rotated, L, smul_apply, smul_smul, hcancel, one_smul,
      rotateSpins_ambient, rotationLinear, sum_apply, smulRight_apply, proj_apply]
  rw [he]
  simpa [abs_of_pos hw₀] using h.scale (8 * w)

theorem RotationBound.const (v : F) : RotationBound (fun _ : E => v) ‖v‖ := by
  refine ⟨contDiff_const, fun j _ => ?_⟩
  cases j with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ j => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, one_pow, mul_one]
              exact norm_nonneg _

theorem rotatedSpin_bound (A : Fin m → I → Skew n) (V : Config I n) (x : I)
    {w : ℝ} (hw : 0 < w) (hw' : 8 * w ≤ 1) (hm : m ≤ 8)
    (hA : ∀ i v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) :
    RotationBound (fun z => (rotateSpins A z V x : Amb n)) 2 := by
  have h := (rotatedSpin_displacement A V x hw hw' hm hA).add
    (RotationBound.const (E := Fin m → ℝ) (V x : Amb n))
  have hv : ‖(V x : Amb n)‖ = 1 := by simp
  simp only [sub_add_cancel, hv] at h
  exact h.le (by linarith)

theorem rotatedSpin_diff (A : Fin m → I → Skew n) (V : Config I n) (x y : I)
    {w : ℝ} (hw : 0 < w) (hw' : 8 * w ≤ 1) (hm : m ≤ 8)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) :
    RotationBound (fun z => (rotateSpins A z V x : Amb n) - rotateSpins A z V y)
      (‖(V x : Amb n) - V y‖ + 16 * w) := by
  have hx := rotatedSpin_displacement A V x hw hw' hm (fun i => hA i x)
  have hy := rotatedSpin_displacement A V y hw hw' hm (fun i => hA i y)
  have h := (RotationBound.const (E := Fin m → ℝ) ((V x : Amb n) - V y)).add (hx.sub hy)
  convert h using 1
  · funext z
    abel
  · ring

theorem tang_smooth {n : ℕ} {e v : E → Amb n} (he : ContDiff ℝ (⊤ : ℕ∞) e)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) fun z => tang (e z) (v z) :=
  hv.sub ((he.inner ℝ hv).smul he)

theorem RotationBound.tang {n : ℕ} {e v : E → Amb n} {b : ℝ}
    (he : RotationBound e 2) (hv : RotationBound v b) (hb : 0 ≤ b) :
    RotationBound (fun z => tang (e z) (v z)) (262145 * b) := by
  have hi := he.bilinear hv (by norm_num) hb (innerSL ℝ) (by
    apply opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    apply opNorm_le_bound _ (norm_nonneg _)
    intro w
    exact abs_real_inner_le_norm v w)
  have h := hi.bilinear he (by positivity) (by norm_num) (lsmul ℝ ℝ) norm_smul_bilinear
  exact (hv.sub h).le (by ring_nf; exact le_rfl)

private def unitCut (n : ℕ) (v : Amb n) : Amb n :=
  Bg.descendingCutoff 1 4 (‖v‖ ^ 2) • v

private theorem unitCut_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (unitCut n) := by
  obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 0
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun v : Amb n => ‖v‖ ^ 2) := by
    simpa only [id_eq, real_inner_self_eq_norm_sq] using
      (contDiff_id.inner ℝ (contDiff_id (E := Amb n)) :
        ContDiff ℝ (⊤ : ℕ∞) fun v : Amb n => inner ℝ v v)
  exact ((h 1 4 (by norm_num)).1.comp hd).smul contDiff_id

private theorem unitCut_bound (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Amb n, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (unitCut n) v‖ ≤ C := by
  obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 0
  have hs := unitCut_smooth n
  let S := Metric.closedBall (0 : Amb n) 2
  have hc (j : ℕ) := hs.continuous_iteratedFDeriv (m := j) (by simp)
  choose c hc using fun j : ℕ => (isCompact_closedBall (0 : Amb n) 2).exists_bound_of_continuousOn
    (hc j).continuousOn
  refine ⟨1 + ∑ j ∈ Finset.range 9, max (c j) 0, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  · intro v j hj
    by_cases hv : v ∈ S
    · exact (hc j v hv).trans ((le_max_left _ _).trans ((Finset.single_le_sum
        (fun k _ => le_max_right (c k) 0) (Finset.mem_range.mpr (by omega))).trans
        (le_add_of_nonneg_left zero_le_one)))
    · have hzero : unitCut n =ᶠ[nhds v] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hv] with q hq
        have hq' : 2 < ‖q‖ := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hq
        have h0 := (h 1 4 (by norm_num)).2.2.2.1 (‖q‖ ^ 2) (by nlinarith)
        simp [unitCut, h0]
      rw [(hzero.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j <;> simp <;> positivity

private theorem cutCoord_eq {n : ℕ} {e q : Sph n} {c : ℝ} (hc : 0 < c) :
    Bg.descendingCutoff (c ^ 2) ((2 * c) ^ 2) (‖(q : Amb n) - e‖ ^ 2) • tang (e : Amb n) q =
      c • tang (e : Amb n) (unitCut n (c⁻¹ • ((q : Amb n) - e))) := by
  have hself : tangL (e : Amb n) e = 0 := by
    have he : ‖(e : Amb n)‖ = 1 := by simp
    simp [tangL, he]
  have heq : Bg.descendingCutoff (c ^ 2) ((2 * c) ^ 2) (‖(q : Amb n) - e‖ ^ 2) =
      Bg.descendingCutoff 1 4 (‖c⁻¹ • ((q : Amb n) - e)‖ ^ 2) := by
    unfold Bg.descendingCutoff
    congr 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
    field_simp
    ring
  rw [heq]
  change _ = c • tangL (e : Amb n) (unitCut n (c⁻¹ • ((q : Amb n) - e)))
  rw [unitCut, map_smul, map_smul, map_sub, hself, sub_zero, smul_smul, smul_smul]
  rw [show c * Bg.descendingCutoff 1 4 (‖c⁻¹ • ((q : Amb n) - e)‖ ^ 2) * c⁻¹ =
    Bg.descendingCutoff 1 4 (‖c⁻¹ • ((q : Amb n) - e)‖ ^ 2) by field_simp]
  rfl

theorem cutCoord_smooth {n : ℕ} {e : E → Amb n} (he : ContDiff ℝ (⊤ : ℕ∞) e)
    (q : Sph n) (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun z =>
      Bg.descendingCutoff (c ^ 2) ((2 * c) ^ 2) (‖(q : Amb n) - e z‖ ^ 2) • tang (e z) q := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (Bg.descendingCutoff (c ^ 2) ((2 * c) ^ 2)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  have hd := (contDiff_const (c := (q : Amb n))).sub he
  have hh : ContDiff ℝ (⊤ : ℕ∞) (fun z => ‖(q : Amb n) - e z‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hd.inner ℝ hd
  exact (hs.comp hh).smul (tang_smooth he contDiff_const)

theorem cutCoord_bound (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {I : Type} {m : ℕ} (A : Fin m → I → Skew n) (V : Config I n)
      (x : I) (q : Sph n) (u w Kc : ℝ), 0 < u → 0 < w → w ≤ 2 * u → 8 * w ≤ 1 →
      1 ≤ Kc → m ≤ 8 →
      (∀ i v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) →
      RotationBound (fun z =>
        let e := rotateSpins A z V x
        Bg.descendingCutoff ((Kc * u) ^ 2) ((2 * (Kc * u)) ^ 2) (‖(q : Amb n) - e‖ ^ 2) •
          tang (e : Amb n) q) (C * Kc * u) := by
  obtain ⟨C, hC, hcut⟩ := unitCut_bound n
  let B : ℝ := (8 : ℕ).factorial * C * 16 ^ (8 : ℕ)
  refine ⟨262145 * B, by dsimp [B]; norm_num; nlinarith only [hC], ?_⟩
  intro I m A V x q u w Kc hu hw hwU hw' hKc hm hA
  let c := Kc * u
  let e : (Fin m → ℝ) → Amb n := fun z => rotateSpins A z V x
  let d := fun z => c⁻¹ • ((q : Amb n) - e z)
  have hc : 0 < c := mul_pos (by linarith) hu
  have he := rotatedSpin_bound A V x hw hw' hm hA
  have hd : ContDiff ℝ (⊤ : ℕ∞) d :=
    ( (contDiff_const (c := (q : Amb n))).sub he.1).const_smul c⁻¹
  have hD (j : ℕ) (hj₁ : 1 ≤ j) (hj₈ : j ≤ 8) :
      ‖iteratedFDeriv ℝ j d 0‖ ≤ (16 : ℝ) ^ j := by
    have hdisp := rotatedSpin_displacement A V x hw hw' hm hA
    have hd' := ((RotationBound.zero (E := Fin m → ℝ) (F := Amb n)).sub hdisp).scale c⁻¹
    let f := fun z => c⁻¹ • ((0 : Amb n) - (e z - V x))
    have hdf : d = f + fun _ => c⁻¹ • ((q : Amb n) - V x) := by
      funext z
      simp only [d, f, Pi.add_apply, ← smul_add]
      congr 1
      abel
    rw [hdf, iteratedFDeriv_add_apply (hd'.1.contDiffAt.of_le (by simp)) contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, add_zero]
    refine (hd'.2 j hj₈).trans ?_
    simp only [one_pow, mul_one, zero_add, abs_of_pos (inv_pos.2 hc)]
    refine le_trans ?_ (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 16) (by omega))
    rw [inv_mul_le_iff₀ hc]
    have huc : u ≤ c := le_mul_of_one_le_left hu.le hKc
    linarith
  have hf : RotationBound (fun z => unitCut n (d z)) B := by
    refine ⟨(unitCut_smooth n).comp hd, fun j hj => ?_⟩
    simp only [one_pow, mul_one]
    refine (norm_iteratedFDeriv_comp_le (unitCut_smooth n) hd (by simp) 0
      (fun i hi => hcut (d 0) i (hi.trans hj)) (fun i hi hij => hD i hi (hij.trans hj))).trans ?_
    dsimp [B]
    gcongr
    norm_num
  have h := (he.tang hf (by dsimp [B]; positivity)).scale c
  convert h using 1
  · funext z
    exact cutCoord_eq hc
  · rw [abs_of_pos hc]
    dsimp [c]
    ring

end

end SigmaModel.ExpCentreMean
