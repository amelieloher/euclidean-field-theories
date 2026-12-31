module

public import KPZ.Proofs.Sec06.OneStep.PairMoment
public import KPZ.Proofs.Sec05.Trial.Insertion
import KPZ.Proofs.Sec05.Trial.Pair

/-!
The weighted pair insertion in Step 2 of the proof of Lemma 6.6.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.OneStep

open Trial

/-- The positional weight in units of the interval scale. -/
@[expose] public noncomputable def positionWeight (l : ℝ≥0∞) {n : ℕ} (X : Fin n → Plane) : ℝ :=
  1 + ∑ i, torusNorm l (X i)

public theorem positionWeight_nonneg (l : ℝ≥0∞) {n : ℕ} (X : Fin n → Plane) :
    0 ≤ positionWeight l X :=
  add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg)

public theorem positionWeight_measurable (l : ℝ≥0∞) (n : ℕ) :
    Measurable (positionWeight l (n := n)) :=
  (Finset.measurable_sum _ fun i _ =>
    (Metric.continuous_infDist_pt (s := lattice l)).measurable.comp
      (measurable_pi_apply i)).const_add 1

public theorem positionWeight_marginal {l : ℝ≥0∞} {m n : ℕ} (e : Fin m ↪ Fin n)
    (X : Fin n → Plane) : positionWeight l (fun i => X (e i)) ≤ positionWeight l X := by
  unfold positionWeight
  apply add_le_add_right
  rw [← Finset.sum_map (f := fun i : Fin n => torusNorm l (X i))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
    Metric.infDist_nonneg

private theorem abs_insertion_of_pair_bound {n : ℕ} (X : Fin (n+2) → Plane)
    {W : Plane → ℝ} {F : ℕ → (Fin n → Plane) → ℝ} {c : ℕ} {B A : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hF : ∀ b (σ : Equiv.Perm (Fin (n+2))), |F b (firstPositions (X ∘ σ))| ≤ B)
    (hW : ∀ i j, i ≠ j → |W (X i - X j)| ≤ A) :
    |insertion W F c X| ≤ insertionConstant n * B * A := by
  let w (a b : Fin (n+2)) := W (X a-X b)
  let T (k : ℕ) (Y : Fin n → Plane) := (if k ≤ c then F (c-k) else 0) Y
  have hT (k : ℕ) (σ : Equiv.Perm (Fin (n+2))) : |T k (firstPositions (X ∘ σ))| ≤ B := by
    by_cases h : k ≤ c
    · simpa only [T, ite_eq_left h] using hF (c-k) σ
    · simpa only [T, ite_eq_right h, Pi.zero_apply, abs_zero] using hB
  have h₁ (σ : Equiv.Perm (Fin (n+2))) :
      |T 1 (firstPositions (X ∘ σ)) - n * F c (firstPositions (X ∘ σ))| ≤ (1+n)*B := by
    let Y := firstPositions (X ∘ σ)
    change |T 1 Y - n * F c Y| ≤ _
    calc
      _ ≤ |T 1 Y| + |n * F c Y| := abs_sub _ _
      _ ≤ B + n*B := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        gcongr
        · exact hT 1 σ
        · exact hF c σ
      _ = _ := by ring
  have h₂ (σ : Equiv.Perm (Fin (n+2))) :
      |(T 2 (firstPositions (X ∘ σ)) - (2*n+1)*T 1 (firstPositions (X ∘ σ)) +
        n*(n+1)*F c (firstPositions (X ∘ σ)))/2| ≤
        (1+ (2*n+1) + n*(n+1))/2 * B := by
    let Y := firstPositions (X ∘ σ)
    change |(T 2 Y - (2*n+1)*T 1 Y + n*(n+1)*F c Y)/2| ≤ _
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ |T 2 Y| + |(2*n+1)*T 1 Y| + |(n*(n+1))*F c Y| :=
        (abs_add_le ..).trans (add_le_add (abs_sub ..) le_rfl)
      _ ≤ B + (2*n+1)*B + n*(n+1)*B := by
        simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2*(n:ℝ)+1)),
          abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)), abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
        gcongr
        · exact hT 2 σ
        · exact hT 1 σ
        · exact hF c σ
      _ = _ := by ring
  have hsum₁ (σ : Equiv.Perm (Fin (n+2))) (i : Fin n) :
      |∑ j ∈ Finset.Ioi i, w (σ (Fin.castAdd 2 i)) (σ (Fin.castAdd 2 j))| ≤ n*A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.Ioi i, A := by
        apply Finset.sum_le_sum
        intro j hj
        exact hW _ _ (fun he => (ne_of_lt (Finset.mem_Ioi.mp hj)) (Fin.castAdd_injective n 2 (σ.injective he)))
      _ = ((Finset.Ioi i).card : ℝ)*A := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast
        ((Finset.card_le_univ (Finset.Ioi i)).trans_eq (Fintype.card_fin n))) hA
  have hsum₂ (σ : Equiv.Perm (Fin (n+2))) :
      |∑ i : Fin n, ∑ j ∈ Finset.Ioi i, w (σ (Fin.castAdd 2 i)) (σ (Fin.castAdd 2 j))| ≤
        (n:ℝ)^2*A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, (n:ℝ)*A := Finset.sum_le_sum fun i _ => hsum₁ σ i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum₃ (σ : Equiv.Perm (Fin (n+2))) :
      |∑ i : Fin n, w (σ (Fin.castAdd 2 i)) (σ (Fin.natAdd n 0))| ≤ n*A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, A := by
        apply Finset.sum_le_sum
        intro i _
        refine hW _ _ fun he => ?_
        have hval := congrArg Fin.val (σ.injective he)
        exact (Nat.ne_of_lt i.isLt) (by simpa using hval)
      _ = _ := by simp
  have hlast (σ : Equiv.Perm (Fin (n+2))) :
      |w (σ (Fin.natAdd n 0)) (σ (Fin.natAdd n 1))| ≤ A :=
    hW _ _ fun he => (by omega : (n : ℕ) ≠ n + 1)
      (congrArg Fin.val (σ.injective he))
  unfold insertion insertionJet
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((Nat.factorial (n+2) : ℝ))⁻¹)]
  have hsum : |∑ σ : Equiv.Perm (Fin (n+2)),
       (F c (firstPositions (X ∘ σ)) * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          w (σ (Fin.castAdd 2 i)) (σ (Fin.castAdd 2 j))) +
        (T 1 (firstPositions (X ∘ σ)) - n * F c (firstPositions (X ∘ σ))) *
          (∑ i : Fin n, w (σ (Fin.castAdd 2 i)) (σ (Fin.natAdd n 0))) +
        (T 2 (firstPositions (X ∘ σ)) - (2*n+1)*T 1 (firstPositions (X ∘ σ)) +
          n*(n+1)*F c (firstPositions (X ∘ σ))) / 2 *
          w (σ (Fin.natAdd n 0)) (σ (Fin.natAdd n 1)))| ≤
      ∑ _σ : Equiv.Perm (Fin (n+2)),
        (B * ((n:ℝ)^2*A) + ((1+n)*B)*(n*A) +
          ((1+(2*n+1)+n*(n+1))/2*B)*A) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro σ _
    apply (abs_add_le ..).trans
    apply add_le_add
    · apply (abs_add_le ..).trans
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hF c _) (hsum₂ σ) (abs_nonneg _) hB)
        (mul_le_mul (h₁ _) (hsum₃ σ) (abs_nonneg _) (by positivity))
    · rw [abs_mul]
      exact mul_le_mul (h₂ _) (hlast σ) (abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  simp only [insertionConstant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem weighted_pair_le {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 1 ≤ r) (hrt : r < t) (hgap : t ≤ r+1)
    {n : ℕ} (Z : Fin (n+1) → Plane) {i j : Fin (n+1)} (hij : i ≠ j)
    {W : Plane → ℝ} (hW : Measurable W) {A B : ℝ}
    (hW₀ : ∀ x, 0 ≤ W x ∧ W x ≤ A) (hB : 0 ≤ B)
    (hmass : ∀ x, (∫⁻ y in cell l, ENNReal.ofReal (W (x-y))) ≤ ENNReal.ofReal B)
    (hmass' : ∀ x, (∫⁻ y in cell l, ENNReal.ofReal (W (y-x))) ≤ ENNReal.ofReal B) :
    ∫⁻ Y, ENNReal.ofReal (W (Y i-Y j)) * ENNReal.ofReal (positionWeight l Y)
      ∂transferKernel l (n+1) ((r,t),Z) ≤
      ENNReal.ofReal (min A (96*B/(t-r)) * ((1+(n+1)*(5+freeHeatBound)) * positionWeight l Z)) := by
  let μ := transferKernel l (n+1) ((r,t),Z)
  let : IsMarkovKernel (transferKernel l (n+1)) :=
    transferKernel_markov (zero_lt_one.trans_le hl) hlt _
  let C := min A (96*B/(t-r))
  have hC : 0 ≤ C := le_min (le_trans (hW₀ 0).1 (hW₀ 0).2) (by positivity)
  have hc : 0 ≤ 5+freeHeatBound := by linarith only [freeHeatBound_pos]
  let w (Y : Fin (n+1) → Plane) := ENNReal.ofReal (W (Y i - Y j))
  let g (k : Fin (n+1)) (Y : Fin (n+1) → Plane) := ENNReal.ofReal (torusNorm l (Y k))
  have hwm : Measurable w := (hW.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).ennreal_ofReal
  have hgm (k : Fin (n+1)) : Measurable (g k) :=
    ((Metric.continuous_infDist_pt (s := lattice l)).measurable.comp (measurable_pi_apply k)).ennreal_ofReal
  have h₀ : ∫⁻ Y, w Y ∂μ ≤ ENNReal.ofReal C := by
    rw [show ENNReal.ofReal C = min (ENNReal.ofReal A) (ENNReal.ofReal (96*B/(t-r))) from ENNReal.ofReal_min _ _]
    exact le_min ((lintegral_mono (μ := μ) fun (Y : Fin (n+1) → Plane) => ENNReal.ofReal_le_ofReal (hW₀ (Y i-Y j)).2).trans_eq
      (by simp [μ])) (lintegral_transfer_pair hl hlt hr hrt hgap Z hij hW hmass)
  have h₁ (k : Fin (n+1)) : ∫⁻ Y, w Y * g k Y ∂μ ≤
      ENNReal.ofReal C * ENNReal.ofReal ((5 + freeHeatBound) * (1 + torusNorm l (Z k))) :=
    weighted_transfer_pair hl hlt hr hrt hgap Z (k := k) hij hW (fun x => (hW₀ x).2) hmass hmass'
  have hNon (Y : Fin (n+1) → Plane) (i : Fin (n+1)) : 0 ≤ torusNorm l (Y i) := Metric.infDist_nonneg
  have he (Y : Fin (n+1) → Plane) : ENNReal.ofReal (positionWeight l Y) = 1 + ∑ k, g k Y := by
    rw [positionWeight, ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun i _ => hNon Y i),
      ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun i _ => hNon Y i)]
  change (∫⁻ Y, w Y * ENNReal.ofReal (positionWeight l Y) ∂μ) ≤ _
  simp_rw [he, mul_add, mul_one, Finset.mul_sum]
  have hme (k : Fin (n+1)) : Measurable (fun Y => w Y * g k Y) := hwm.mul (hgm k)
  rw [lintegral_add_left hwm, lintegral_finsetSum _ (fun k _ => hme k)]
  refine (add_le_add h₀ (Finset.sum_le_sum fun k _ => h₁ k)).trans ?_
  rw [← Finset.mul_sum, ← mul_one_add, ENNReal.ofReal_mul hC]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sum_of_nonneg
    (fun k _ => mul_nonneg hc (add_nonneg zero_le_one (show 0 ≤ torusNorm l (Z k) from Metric.infDist_nonneg))),
    ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun _ _ =>
      mul_nonneg hc (add_nonneg zero_le_one (show 0 ≤ torusNorm l (Z _) from Metric.infDist_nonneg)))]
  apply ENNReal.ofReal_le_ofReal
  have hweight (k : Fin (n+1)) : 1 + torusNorm l (Z k) ≤ positionWeight l Z :=
    add_le_add_right (Finset.single_le_sum (fun _ _ => Metric.infDist_nonneg) (Finset.mem_univ k)) _
  calc
    _ ≤ 1 + ∑ _k : Fin (n+1), (5+freeHeatBound) * positionWeight l Z :=
      add_le_add_right (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hweight k) hc) _
    _ ≤ _ := by
      have hZ : 1 ≤ positionWeight l Z := le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      linarith only [hZ]

public theorem transfer_weight_bound {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 1 ≤ r) (hrt : r ≤ t) (hgap : t ≤ r+1) {n : ℕ}
    (Z : Fin n → Plane) {f : (Fin n → Plane) → ℝ} (hf : Measurable f)
    (hb : ∀ X, |f X| ≤ positionWeight l X) :
    |freeTransfer l r t f Z| ≤ (1+n*(5+freeHeatBound)) * positionWeight l Z := by
  have hc : 0 ≤ (5:ℝ)+freeHeatBound := by linarith only [freeHeatBound_pos]
  have hC : 1 ≤ (1:ℝ)+n*(5+freeHeatBound) := le_add_of_nonneg_right (by positivity)
  rcases hrt.lt_or_eq with hrt | rfl
  · let μ := transferKernel l n ((r,t),Z)
    let : IsMarkovKernel (transferKernel l n) :=
      transferKernel_markov (zero_lt_one.trans_le hl) hlt _
    rw [← transferKernel_integral (zero_lt_one.trans_le hr) f hf Z, ← Real.norm_eq_abs]
    have he : ‖∫ Y, f Y ∂μ‖ₑ ≤
        ENNReal.ofReal ((1+n*(5+freeHeatBound)) * positionWeight l Z) := calc
      _ ≤ ∫⁻ Y, ‖f Y‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ Y, ENNReal.ofReal (positionWeight l Y) ∂μ :=
        lintegral_mono fun Y => (Real.enorm_eq_ofReal_abs _).trans_le (ENNReal.ofReal_le_ofReal (hb Y))
      _ ≤ _ := by
        have hμ₀ : μ Set.univ = 1 := measure_univ
        have hh (Y : Fin n → Plane) : ENNReal.ofReal (positionWeight l Y) =
            1 + ∑ k, ENNReal.ofReal (torusNorm l (Y k)) := by
          have ht (i : Fin n) : 0 ≤ torusNorm l (Y i) := Metric.infDist_nonneg
          rw [positionWeight, ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun i _ => ht i),
            ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun i _ => ht i)]
        simp_rw [hh]
        have hme (k : Fin n) : Measurable (fun Y : Fin n → Plane =>
            ENNReal.ofReal (torusNorm l (Y k))) :=
          ((Metric.continuous_infDist_pt (s := lattice l)).measurable.comp
            (measurable_pi_apply k)).ennreal_ofReal
        rw [lintegral_add_left measurable_const, lintegral_const, hμ₀, mul_one,
          lintegral_finsetSum _ (fun k _ => hme k)]
        refine (add_le_add_right (Finset.sum_le_sum (fun k _ =>
          transfer_coordinate_weight hl hlt hr hrt hgap Z k)) _).trans ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sum_of_nonneg
          (fun k _ => mul_nonneg hc (add_nonneg zero_le_one (show 0 ≤ torusNorm l (Z k) from Metric.infDist_nonneg))),
          ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun _ _ =>
            mul_nonneg hc (add_nonneg zero_le_one (show 0 ≤ torusNorm l (Z _) from Metric.infDist_nonneg)))]
        apply ENNReal.ofReal_le_ofReal
        have hweight (k : Fin n) : 1 + torusNorm l (Z k) ≤ positionWeight l Z :=
          add_le_add_right (Finset.single_le_sum (fun _ _ => Metric.infDist_nonneg) (Finset.mem_univ k)) _
        calc
          _ ≤ 1 + ∑ _k : Fin n, (5+freeHeatBound) * positionWeight l Z :=
            add_le_add_right (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hweight k) hc) _
          _ ≤ _ := by
            have hZ : 1 ≤ positionWeight l Z := le_add_of_nonneg_right
              (Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            linarith only [hZ]
    rw [← ofReal_norm] at he
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans hC)
      (positionWeight_nonneg _ _))).mp he
  · rw [freeTransfer, ite_eq_right (lt_irrefl _)]
    exact (hb Z).trans (le_mul_of_one_le_left (positionWeight_nonneg _ _) hC)

public theorem transfer_weighted_insertion {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 1 ≤ r) (hrt : r < t) (hgap : t ≤ r+1) {n : ℕ}
    {W : Plane → ℝ} (hWm : Measurable W) {F : ℕ → (Fin n → Plane) → ℝ}
    (hFm : ∀ b, Measurable (F b)) (c : ℕ) {B A u : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hu : 0 ≤ u) (hF : ∀ b Y, |F b Y| ≤ B * positionWeight l Y)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ A)
    (hmass : ∀ x, (∫⁻ y in cell l, ENNReal.ofReal (W (x-y))) ≤ ENNReal.ofReal u)
    (hmass' : ∀ x, (∫⁻ y in cell l, ENNReal.ofReal (W (y-x))) ≤ ENNReal.ofReal u)
    (Z : Fin (n+2) → Plane) :
    |freeTransfer l r t (insertion W F c) Z| ≤
      insertionConstant n * B * (n+2)^2 * min A (96*u/(t-r)) *
        ((1+(n+2)*(5+freeHeatBound)) * positionWeight l Z) := by
  classical
  let V := Fin (n+2) → Plane
  let μ := transferKernel l (n+2) ((r,t),Z)
  let Q (Y : V) := ∑ i : Fin (n+2), ∑ j ∈ Finset.univ.erase i, W (Y i - Y j)
  let g := insertion W F c
  have hg : Measurable g :=
    (measurable_insertion_param (A := Unit) hWm
      (F := fun _ => F) (fun b => (hFm b).comp measurable_snd) c).comp
      (f := fun Y : V => ((), Y)) (measurable_prodMk_left (x := ()))
  have hQ (X : V) : 0 ≤ Q X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hW _).1
  have hX (X : V) : |g X| ≤ insertionConstant n * (B * positionWeight l X) * Q X := by
    refine abs_insertion_of_pair_bound X (mul_nonneg hB (positionWeight_nonneg _ _))
      (hQ X) (fun b Y => ?_) (fun i j hij => ?_)
    · let e : Fin n ↪ Fin (n+2) := (Fin.castAddEmb 2).trans Y.toEmbedding
      exact (hF b _).trans (mul_le_mul_of_nonneg_left (positionWeight_marginal e X) hB)
    · rw [abs_of_nonneg (hW _).1]
      exact (Finset.single_le_sum (f := fun j => W (X i - X j)) (fun _ _ => (hW _).1)
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)).trans
        (Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.univ.erase a, W (X a-X b))
          (fun _ _ => Finset.sum_nonneg fun _ _ => (hW _).1) (Finset.mem_univ i))
  have hm (i j : Fin (n+2)) : Measurable (fun Y : V => ENNReal.ofReal (W (Y i-Y j))) :=
    (hWm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).ennreal_ofReal
  let P := min A (96*u/(t-r))
  let C := (1+(n+2)*(5+freeHeatBound)) * positionWeight l Z
  have hP : 0 ≤ P := le_min hA (by positivity)
  have hC : 0 ≤ C := mul_nonneg (by positivity [freeHeatBound_pos]) (positionWeight_nonneg _ _)
  have hpair (i j : Fin (n+2)) (hij : i ≠ j) :
      (∫⁻ Y, ENNReal.ofReal (W (Y i-Y j)) * ENNReal.ofReal (positionWeight l Y) ∂μ) ≤
        ENNReal.ofReal (P*C) :=
    by simpa only [P, C, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      weighted_pair_le hl hlt hr hrt hgap Z hij hWm hW hu hmass hmass'
  have hQint : (∫⁻ Y, ENNReal.ofReal (Q Y) * ENNReal.ofReal (positionWeight l Y) ∂μ) ≤
      ENNReal.ofReal ((n+2)^2 * (P*C)) := by
    simp only [Q, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => (hW _).1), ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => (hW _).1), Finset.sum_mul]
    have hme (i j : Fin (n+2)) :
        Measurable (fun Y : V => ENNReal.ofReal (W (Y i-Y j)) * ENNReal.ofReal (positionWeight l Y)) :=
      (hm i j).mul (positionWeight_measurable l _).ennreal_ofReal
    rw [lintegral_finsetSum _ (fun _ _ => Finset.measurable_sum _ fun _ _ => hme _ _)]
    calc
      _ = ∑ i : Fin (n+2), ∑ j ∈ Finset.univ.erase i,
          ∫⁻ Y, ENNReal.ofReal (W (Y i-Y j)) * ENNReal.ofReal (positionWeight l Y) ∂μ := by
        exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun j _ => hme i j
      _ ≤ ∑ _i : Fin (n+2), ∑ _j : Fin (n+2), ENNReal.ofReal (P*C) := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.sum_le_sum fun j hj => hpair i j (Finset.ne_of_mem_erase hj).symm).trans
          (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [← ENNReal.ofReal_natCast (n+2), ← ENNReal.ofReal_mul (Nat.cast_nonneg (n+2))]
        congr 1
        push_cast
        ring
  rw [← transferKernel_integral (zero_lt_one.trans_le hr) g hg Z, ← Real.norm_eq_abs]
  have hIB : 0 ≤ insertionConstant n * B := mul_nonneg (insertionConstant_nonneg _) hB
  have hqm : Measurable (fun Y => ENNReal.ofReal (Q Y) * ENNReal.ofReal (positionWeight l Y)) :=
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      hWm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).ennreal_ofReal.mul
      (positionWeight_measurable l _).ennreal_ofReal
  have hi : ‖∫ Y, g Y ∂μ‖ₑ ≤ ENNReal.ofReal
      (insertionConstant n * B * ((n+2)^2 * (P*C))) := calc
    _ ≤ ∫⁻ Y, ‖g Y‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ Y, ENNReal.ofReal (insertionConstant n * B) *
        (ENNReal.ofReal (Q Y) * ENNReal.ofReal (positionWeight l Y)) ∂μ :=
      lintegral_mono fun Y => by
        rw [← ENNReal.ofReal_mul (hQ Y), ← ENNReal.ofReal_mul hIB, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((hX Y).trans_eq (by ring))
    _ ≤ _ := by
      rw [lintegral_const_mul _ hqm, ENNReal.ofReal_mul hIB]
      exact mul_le_mul_right hQint _
  rw [← ofReal_norm] at hi
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hi).trans_eq (by ring)

end KPZ.OneStep
