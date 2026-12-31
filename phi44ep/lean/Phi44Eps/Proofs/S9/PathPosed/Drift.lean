module

public import Phi44Eps.Proofs.S9.PathPosed.Means
import Phi44Eps.Proofs.S5.Sources.Test
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# The drift of the backward path

The drift `(Q_u ∂W̄_u(h))(x)` is a finite sum over `i` of sums `∑_z q_u(x,z) κ_i m_{i,u}(κ_i h∘ρ_i)(z)` over `ℤ³`, in both situations of Section 9 (`paper/phi44eps.tex`, lines 3156–3173): `ρ_i(y)` is the point of the space `X` that
belongs to the site `y` of the `i`-th lattice, and `m_{i,u}` is the mean of the `i`-th law. From the properties `IsMeanFamily` of the means and an exponentially decaying bound of `q` follow the conditions of `Volterra.lean` and
`Tangent.lean`: the majorant is the kernel `L = Q G(0)` of line 3188.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.PathPosed

variable {X I : Type} [Fintype I]

/-- The source `κ_i f∘ρ_i` of the `i`-th law. -/
@[expose] noncomputable def lawSource (ρ : I × Site → X) (κ : I → ℝ) (i : I) (f : X → ℝ) : Field := fun y => κ i * f (ρ (i, y))

/-- The drift. -/
@[expose] noncomputable def sumDrift (ρ : I × Site → X) (κ : I → ℝ) (q : ℝ → X → I × Site → ℝ) (m : I → ℝ → Field → Site → ℝ) (u : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ i, ∑' z, q u x (i, z) * (κ i * m i u (lawSource ρ κ i f) z)

/-- The derivative of the drift at `f` in the direction `v`. -/
@[expose] noncomputable def sumResponse (ρ : I × Site → X) (κ : I → ℝ) (q : ℝ → X → I × Site → ℝ) (c : I → ℝ → Field → Site → Site → ℝ) (u : ℝ) (f v : X → ℝ) (x : X) : ℝ :=
  ∑ i, ∑' p : Site × Site, q u x (i, p.1) * (κ i * c i u (lawSource ρ κ i f) p.1 p.2 * lawSource ρ κ i v p.2)

/-- The kernel that dominates the differences of the drift. -/
@[expose] noncomputable def driftMajorant (κ : I → ℝ) (qb : X → I × Site → ℝ≥0∞) (G : I → Site → ℝ≥0∞) (x : X) (j : I × Site) : ℝ≥0∞ :=
  ∑' z, qb x (j.1, z) * (ENNReal.ofReal |κ j.1| * (G j.1 (j.2 - z) * ENNReal.ofReal |κ j.1|))

/-- The conditions on the data of the drift. -/
structure IsDriftData (w : X → ℝ) (a b : ℝ) (ρ : I × Site → X) (q : ℝ → X → I × Site → ℝ) (qb : X → I × Site → ℝ≥0∞) (G : I → Site → ℝ≥0∞)
    (m : I → ℝ → Field → Site → ℝ) (c : I → ℝ → Field → Site → Site → ℝ) : Prop where
  fam : ∀ i, IsMeanFamily a b (G i) (m i) (c i)
  pos : ∀ x, 0 < w x
  weight : ∃ C : ℝ, 0 < C ∧ ∀ i y, w (ρ (i, y)) ≤ C * siteWeight y
  bound : ∀ u ∈ Set.Icc a b, ∀ x j, ENNReal.ofReal |q u x j| ≤ qb x j
  row : ∃ K : ℝ, 0 < K ∧ ∀ x i, ∑' z, qb x (i, z) * ENNReal.ofReal (siteWeight z) ≤ ENNReal.ofReal (K * w x)
  meas : ∀ x j, AEStronglyMeasurable (fun u => q u x j) (volume.restrict (Set.Icc a b))

/-! ### Sums in `ℝ` and in `[0,∞]` -/

private theorem summable_of_ofReal {ι : Type} {f : ι → ℝ} (h : ∑' i, ENNReal.ofReal |f i| ≠ ⊤) : Summable f :=
  Summable.of_enorm (by simpa only [Real.enorm_eq_ofReal_abs] using h)

private theorem ofReal_abs_tsum_le {ι : Type} (f : ι → ℝ) : ENNReal.ofReal |∑' i, f i| ≤ ∑' i, ENNReal.ofReal |f i| := by
  simpa only [Real.enorm_eq_ofReal_abs] using enorm_tsum_le_tsum_enorm (f := f)

private theorem ofReal_abs_tsum_sub_le {ι : Type} {f f' : ι → ℝ} (h : ∑' i, ENNReal.ofReal |f i| ≠ ⊤) (h' : ∑' i, ENNReal.ofReal |f' i| ≠ ⊤) :
    ENNReal.ofReal |∑' i, f i - ∑' i, f' i| ≤ ∑' i, ENNReal.ofReal |f i - f' i| := by
  rw [← (summable_of_ofReal h).tsum_sub (summable_of_ofReal h')]
  exact ofReal_abs_tsum_le _

private theorem ofReal_abs_sum_le (f : I → ℝ) : ENNReal.ofReal |∑ i, f i| ≤ ∑ i, ENNReal.ofReal |f i| :=
  (ENNReal.ofReal_le_ofReal (abs_sum_le_sum_abs _ _)).trans_eq (ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _)

private theorem ofReal_abs_mul (s t : ℝ) : ENNReal.ofReal |s * t| = ENNReal.ofReal |s| * ENNReal.ofReal |t| := by
  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg s)]

private theorem aestronglyMeasurable_tsum {ι : Type} [Countable ι] {μ : Measure ℝ} {F : ι → ℝ → ℝ} (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (hs : ∀ᵐ u ∂μ, Summable fun i => F i u) : AEStronglyMeasurable (fun u => ∑' i, F i u) μ :=
  aestronglyMeasurable_of_tendsto_ae atTop (f := fun (s : Finset ι) u => ∑ i ∈ s, F i u) (fun s => Finset.aestronglyMeasurable_fun_sum s fun i _ => hF i)
    (hs.mono fun _ h => h.hasSum)

section

variable {w : X → ℝ} {a b : ℝ} {ρ : I × Site → X} {κ : I → ℝ} {q : ℝ → X → I × Site → ℝ} {qb : X → I × Site → ℝ≥0∞} {G : I → Site → ℝ≥0∞}
  {m : I → ℝ → Field → Site → ℝ} {c : I → ℝ → Field → Site → Site → ℝ}

omit [Fintype I] in
theorem IsDriftData.grows_source (H : IsDriftData w a b ρ q qb G m c) {f : X → ℝ} (hf : Grows w f) (i : I) : Grows siteWeight (lawSource ρ κ i f) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨C, hC, hw⟩ := H.weight
  refine ⟨|κ i| * (|A| * C), fun y => ?_⟩
  rw [lawSource, abs_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hA _).trans ?_) (abs_nonneg _)
  exact mul_le_mul (le_abs_self A) (hw i y) (H.pos _).le (abs_nonneg A)

omit [Fintype I] in
theorem IsDriftData.regular_source (H : IsDriftData w a b ρ q qb G m c) {U : ℝ → X → ℝ} (hU : Regular w a b U) (i : I) :
    Regular siteWeight a b fun u => lawSource ρ κ i (U u) := by
  obtain ⟨A, hA⟩ := hU.growth
  obtain ⟨C, hC, hw⟩ := H.weight
  refine ⟨⟨|κ i| * (|A| * C), fun u hu y => ?_⟩, fun y => continuousOn_const.mul (hU.continuousOn _)⟩
  rw [lawSource, abs_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hA u hu _).trans ?_) (abs_nonneg _)
  exact mul_le_mul (le_abs_self A) (hw i y) (H.pos _).le (abs_nonneg A)

omit [Fintype I] in
/-- The kernel `Q G`, applied to a function. -/
private theorem tsum_majorant (x : X) (i : I) (e : Site → ℝ≥0∞) :
    ∑' z, qb x (i, z) * (ENNReal.ofReal |κ i| * ∑' y, G i (y - z) * (ENNReal.ofReal |κ i| * e y)) = ∑' y, driftMajorant κ qb G x (i, y) * e y := by
  simp only [driftMajorant, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => tsum_congr fun z => by ring

private theorem tsum_shift_weight {G : Site → ℝ≥0∞} {K : ℝ} (hK : ∑' y, G y * ENNReal.ofReal (siteWeight y) ≤ ENNReal.ofReal K) (z : Site) :
    ∑' y, G (y - z) * ENNReal.ofReal (siteWeight y) ≤ ENNReal.ofReal K * ENNReal.ofReal (siteWeight z) := by
  calc _ ≤ ∑' y, G (y - z) * ENNReal.ofReal (siteWeight (y - z)) * ENNReal.ofReal (siteWeight z) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        rw [mul_assoc, ← ENNReal.ofReal_mul (siteWeight_pos _).le]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        have h := Sources.pow_weight_add_le zero_le_one 1 (y - z) z
        rw [sub_add_cancel] at h
        simpa only [siteWeight, pow_one, one_mul] using h
    _ = (∑' y, G y * ENNReal.ofReal (siteWeight y)) * ENNReal.ofReal (siteWeight z) := by
        rw [ENNReal.tsum_mul_right]
        congr 1
        exact (Equiv.subRight z).tsum_eq fun y => G y * ENNReal.ofReal (siteWeight y)
    _ ≤ _ := mul_le_mul_left hK _

/-- One row of the majorant. -/
private theorem IsDriftData.exists_row (H : IsDriftData w a b ρ q qb G m c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x i, ∑' y, driftMajorant κ qb G x (i, y) * ENNReal.ofReal (siteWeight y) ≤ ENNReal.ofReal (K * w x) := by
  obtain ⟨K₁, hK₁, h1⟩ := H.row
  choose M hM h2 using fun i => (H.fam i).mass
  have hS : 0 ≤ ∑ i, |κ i| * (|κ i| * M i) * K₁ := sum_nonneg fun i _ => by
    have := hM i
    positivity
  refine ⟨∑ i, |κ i| * (|κ i| * M i) * K₁ + K₁, by linarith, fun x i => ?_⟩
  have hMi := hM i
  calc _ = ∑' z, qb x (i, z) * (ENNReal.ofReal |κ i| * ∑' y, G i (y - z) * (ENNReal.ofReal |κ i| * ENNReal.ofReal (siteWeight y))) := (tsum_majorant x i _).symm
    _ ≤ ∑' z, ENNReal.ofReal (|κ i| * (|κ i| * M i)) * (qb x (i, z) * ENNReal.ofReal (siteWeight z)) := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        have h3 : ∑' y, G i (y - z) * (ENNReal.ofReal |κ i| * ENNReal.ofReal (siteWeight y)) ≤ ENNReal.ofReal |κ i| * (ENNReal.ofReal (M i) * ENNReal.ofReal (siteWeight z)) := by
          refine le_trans (le_of_eq ?_) (mul_le_mul_right (tsum_shift_weight (h2 i) z) _)
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun y => by ring
        refine (mul_le_mul_right (mul_le_mul_right h3 _) _).trans_eq ?_
        rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)]
        ring
    _ ≤ ENNReal.ofReal (|κ i| * (|κ i| * M i)) * ENNReal.ofReal (K₁ * w x) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (h1 x i) _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (H.pos x).le)
        have := single_le_sum (f := fun i => |κ i| * (|κ i| * M i) * K₁) (fun i _ => by have := hM i; positivity) (mem_univ i)
        linarith

theorem IsDriftData.exists_isMajorant (H : IsDriftData w a b ρ q qb G m c) (κ : I → ℝ) : ∃ K, IsMajorant w ρ (driftMajorant κ qb G) K := by
  obtain ⟨K, hK, h⟩ := H.exists_row (κ := κ)
  obtain ⟨C, hC, hw⟩ := H.weight
  refine ⟨(Fintype.card I + 1) * (C * K), H.pos, by positivity, fun x => ?_⟩
  rw [ENNReal.tsum_prod', tsum_fintype]
  have h1 (i : I) : ∑' y, driftMajorant κ qb G x (i, y) * ENNReal.ofReal (w (ρ (i, y))) ≤ ENNReal.ofReal (C * K * w x) := by
    calc _ ≤ ∑' y, ENNReal.ofReal C * (driftMajorant κ qb G x (i, y) * ENNReal.ofReal (siteWeight y)) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          rw [mul_left_comm, ← ENNReal.ofReal_mul hC.le]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hw i y)) _
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_left, mul_assoc, ENNReal.ofReal_mul hC.le]
          exact mul_le_mul_right (h x i) _
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  have h0 : 0 ≤ C * K * w x := mul_nonneg (by positivity) (H.pos x).le
  rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The sums against the majorant are finite. -/
private theorem IsDriftData.tsum_ne_top (H : IsDriftData w a b ρ q qb G m c) {v : X → ℝ} (hv : Grows w v) (x : X) (i : I) :
    ∑' y, driftMajorant κ qb G x (i, y) * ENNReal.ofReal |v (ρ (i, y))| ≠ ⊤ := by
  obtain ⟨K, hL⟩ := H.exists_isMajorant κ
  obtain ⟨A, hA⟩ := hv
  have h := hL.tsum_le (abs_nonneg A) (e := fun x => ENNReal.ofReal |v x|)
    (fun x => ENNReal.ofReal_le_ofReal ((hA x).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (H.pos x).le))) x
  rw [ENNReal.tsum_prod', tsum_fintype] at h
  exact ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    (single_le_sum (f := fun i => ∑' y, driftMajorant κ qb G x (i, y) * ENNReal.ofReal |v (ρ (i, y))|) (fun _ _ => zero_le) (mem_univ i))

/-! ### The drift -/

omit [Fintype I] in
/-- One term of the difference of the drifts. -/
private theorem IsDriftData.tsum_mean_le (H : IsDriftData w a b ρ q qb G m c) {u : ℝ} (hu : u ∈ Set.Icc a b) {f f' : X → ℝ} (hf : Grows w f) (hf' : Grows w f') (x : X) (i : I) :
    ∑' z, ENNReal.ofReal |q u x (i, z) * (κ i * m i u (lawSource ρ κ i f) z) - q u x (i, z) * (κ i * m i u (lawSource ρ κ i f') z)| ≤
      ∑' y, driftMajorant κ qb G x (i, y) * ENNReal.ofReal |f (ρ (i, y)) - f' (ρ (i, y))| := by
  rw [← tsum_majorant]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [← mul_sub, ← mul_sub, ofReal_abs_mul, ofReal_abs_mul]
  refine mul_le_mul' (H.bound u hu x _) (mul_le_mul_right (((H.fam i).lip u hu _ _ (H.grows_source hf i) (H.grows_source hf' i) z).trans_eq ?_) _)
  exact tsum_congr fun y => by rw [lawSource, lawSource, ← mul_sub, ofReal_abs_mul]

private theorem IsDriftData.tsum_mean_ne_top (H : IsDriftData w a b ρ q qb G m c) {u : ℝ} (hu : u ∈ Set.Icc a b) {f : X → ℝ} (hf : Grows w f) (x : X) (i : I) :
    ∑' z, ENNReal.ofReal |q u x (i, z) * (κ i * m i u (lawSource ρ κ i f) z)| ≠ ⊤ := by
  have h := H.tsum_mean_le (κ := κ) hu hf grows_zero x i
  have h0 : lawSource ρ κ i 0 = 0 := by
    funext y
    simp [lawSource]
  simp only [h0, (H.fam i).zero u hu, mul_zero, sub_zero, Pi.zero_apply] at h
  exact ne_top_of_le_ne_top (H.tsum_ne_top hf x i) h

theorem IsDriftData.isLipschitz_drift (H : IsDriftData w a b ρ q qb G m c) (κ : I → ℝ) : IsLipschitz w ρ (driftMajorant κ qb G) a b (sumDrift ρ κ q m) := by
  refine ⟨fun u hu x => ?_, fun u hu f f' hf hf' x => ?_, fun U hU x => ?_⟩
  · have h0 (i : I) : lawSource ρ κ i 0 = 0 := by
      funext y
      simp [lawSource]
    simp only [sumDrift, h0, (H.fam _).zero u hu, mul_zero, tsum_zero, sum_const_zero]
  · rw [sumDrift, sumDrift, ← sum_sub_distrib, ENNReal.tsum_prod', tsum_fintype]
    refine (ofReal_abs_sum_le _).trans (sum_le_sum fun i _ => ?_)
    exact (ofReal_abs_tsum_sub_le (H.tsum_mean_ne_top hu hf x i) (H.tsum_mean_ne_top hu hf' x i)).trans (H.tsum_mean_le hu hf hf' x i)
  · refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => aestronglyMeasurable_tsum (fun z => (H.meas x (i, z)).mul (((H.fam i).meas_mean _ (H.regular_source hU i) z).const_mul _)) ?_
    exact (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => summable_of_ofReal (H.tsum_mean_ne_top hu (hU.grows hu) x i))

/-! ### The response -/

omit [Fintype I] in
private theorem IsDriftData.tsum_cov_le (H : IsDriftData w a b ρ q qb G m c) {u : ℝ} (hu : u ∈ Set.Icc a b) {f v : X → ℝ} (hf : Grows w f) (x : X) (i : I) :
    ∑' p : Site × Site, ENNReal.ofReal |q u x (i, p.1) * (κ i * c i u (lawSource ρ κ i f) p.1 p.2 * lawSource ρ κ i v p.2)| ≤
      ∑' y, driftMajorant κ qb G x (i, y) * ENNReal.ofReal |v (ρ (i, y))| := by
  rw [← tsum_majorant, ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun z => ?_
  simp only [ofReal_abs_mul, ENNReal.tsum_mul_left, mul_assoc]
  refine mul_le_mul' (H.bound u hu x _) (mul_le_mul_right (ENNReal.tsum_le_tsum fun y => ?_) _)
  rw [lawSource, ofReal_abs_mul]
  exact mul_le_mul_left ((H.fam i).cov u hu _ (H.grows_source hf i) z y) _

theorem IsDriftData.isLipschitz_response (H : IsDriftData w a b ρ q qb G m c) (κ : I → ℝ) {U : ℝ → X → ℝ} (hU : Regular w a b U) :
    IsLipschitz w ρ (driftMajorant κ qb G) a b fun u => sumResponse ρ κ q c u (U u) := by
  have hfin {u : ℝ} (hu : u ∈ Set.Icc a b) {v : X → ℝ} (hv : Grows w v) (x : X) (i : I) := ne_top_of_le_ne_top (H.tsum_ne_top hv x i) (H.tsum_cov_le (v := v) (κ := κ) hu (hU.grows hu) x i)
  refine ⟨fun u hu x => ?_, fun u hu f f' hf hf' x => ?_, fun V hV x => ?_⟩
  · simp only [sumResponse, lawSource, Pi.zero_apply, mul_zero, tsum_zero, sum_const_zero]
  · simp only [sumResponse]
    rw [← sum_sub_distrib, ENNReal.tsum_prod', tsum_fintype]
    refine (ofReal_abs_sum_le _).trans (sum_le_sum fun i _ => ?_)
    refine (ofReal_abs_tsum_sub_le (hfin hu hf x i) (hfin hu hf' x i)).trans (le_trans (le_of_eq ?_) (H.tsum_cov_le (v := fun x => f x - f' x) (κ := κ) hu (hU.grows hu) x i))
    refine tsum_congr fun p => ?_
    congr 2
    simp only [lawSource]
    ring
  · refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => aestronglyMeasurable_tsum (fun p => (H.meas x (i, p.1)).mul
      ((((H.fam i).meas_cov _ (H.regular_source hU i) p.1 p.2).const_mul _).mul (((H.regular_source hV i).continuousOn p.2).aestronglyMeasurable measurableSet_Icc))) ?_
    exact (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => summable_of_ofReal (hfin hu (hV.grows hu) x i))

/-- **The response is the derivative of the drift.** -/
theorem IsDriftData.hasDerivAt_drift (H : IsDriftData w a b ρ q qb G m c) (κ : I → ℝ) {u : ℝ} (hu : u ∈ Set.Icc a b) {f v : X → ℝ} (hf : Grows w f) (hv : Grows w v) (x : X) :
    HasDerivAt (fun t : ℝ => sumDrift ρ κ q m u (f + t • v) x) (sumResponse ρ κ q c u f v x) 0 := by
  have hsrc (i : I) (t : ℝ) : lawSource ρ κ i (f + t • v) = lawSource ρ κ i f + t • lawSource ρ κ i v := by
    funext y
    simp only [lawSource, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hadd (t : ℝ) : Grows w (f + t • v) := by
    obtain ⟨A, hA⟩ := hf
    obtain ⟨B, hB⟩ := hv
    refine ⟨A + |t| * B, fun x => ?_⟩
    rw [add_mul, mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add (hA x) ?_)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg t)
  refine HasDerivAt.fun_sum fun i _ => ?_
  -- the terms of the series over `z`
  let d : Site → ℝ → ℝ := fun z t => q u x (i, z) * (κ i * ∑' y, c i u (lawSource ρ κ i (f + t • v)) z y * lawSource ρ κ i v y)
  let B : Site → ℝ≥0∞ := fun z => qb x (i, z) * (ENNReal.ofReal |κ i| * ∑' y, G i (y - z) * (ENNReal.ofReal |κ i| * ENNReal.ofReal |v (ρ (i, y))|))
  have hB : ∑' z, B z ≠ ⊤ := by
    simp only [B]
    rw [tsum_majorant]
    exact H.tsum_ne_top hv x i
  have hdB (z : Site) (t : ℝ) : ENNReal.ofReal |d z t| ≤ B z := by
    simp only [d, B]
    rw [ofReal_abs_mul, ofReal_abs_mul]
    refine mul_le_mul' (H.bound u hu x _) (mul_le_mul_right ((ofReal_abs_tsum_le _).trans (ENNReal.tsum_le_tsum fun y => ?_)) _)
    rw [ofReal_abs_mul, lawSource, ofReal_abs_mul]
    exact mul_le_mul_left ((H.fam i).cov u hu _ (H.grows_source (hadd t) i) z y) _
  have hd (z : Site) (t : ℝ) : HasDerivAt (fun t : ℝ => q u x (i, z) * (κ i * m i u (lawSource ρ κ i (f + t • v)) z)) (d z t) t := by
    refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
    have h := (H.fam i).deriv u hu (lawSource ρ κ i (f + t • v)) (lawSource ρ κ i v) (H.grows_source (hadd t) i) (H.grows_source hv i) z
    have h' := HasDerivAt.scomp_of_eq t h ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    rw [one_smul] at h'
    refine h'.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [Function.comp_apply, id, hsrc]
    congr 1
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have key := hasDerivAt_tsum (ENNReal.summable_toReal hB) hd (fun z t => ?_) (y₀ := 0) (summable_of_ofReal (H.tsum_mean_ne_top hu (hadd 0) x i)) 0
  · refine key.congr_deriv ?_
    have hs := summable_of_ofReal (ne_top_of_le_ne_top (H.tsum_ne_top hv x i) (H.tsum_cov_le (v := v) (κ := κ) hu hf x i))
    rw [hs.tsum_prod]
    refine tsum_congr fun z => ?_
    simp only [d, zero_smul, add_zero, mul_assoc, tsum_mul_left]
  · rw [Real.norm_eq_abs, ← ENNReal.toReal_ofReal (abs_nonneg (d z t))]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hB (ENNReal.le_tsum z)) (hdB z t)

end

end Phi44Eps.Proofs.PathPosed
