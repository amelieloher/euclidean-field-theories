module

public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec05.Trial.Pair
import KPZ.Proofs.Sec05.Trial.Signed
import KPZ.Proofs.Sec08.Resolvent.Weight
import KPZ.Proofs.Foundations.Weight.Lattice

/-!
# Insertion of a pair factor

The coefficientwise insertion has the bounds of Step 1 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Trial

public theorem measurable_insertion_param {A : Type*} [MeasurableSpace A] {n : ℕ}
    {W : Plane → ℝ} (hW : Measurable W) {F : A → ℕ → (Fin n → Plane) → ℝ}
    (hF : ∀ c, Measurable (fun p : A × (Fin n → Plane) => F p.1 c p.2)) (c : ℕ) :
    Measurable (fun p : A × (Fin (n+2) → Plane) => insertion W (F p.1) c p.2) := by
  let G := A × (Fin (n+2) → Plane)
  have hpre (σ : Equiv.Perm (Fin (n+2))) (b : ℕ) :
      Measurable (fun p : G => F p.1 b (firstPositions (p.2 ∘ σ))) :=
    (hF b).comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (σ (Fin.castAdd 2 i))).comp measurable_snd))
  have hs (σ : Equiv.Perm (Fin (n+2))) (k : ℕ) :
      Measurable (fun p : G => (if k ≤ c then F p.1 (c-k) else 0)
        (firstPositions (p.2 ∘ σ))) := by
    by_cases h : k ≤ c
    · simpa only [ite_eq_left h] using hpre σ (c-k)
    · simp only [ite_eq_right h, Pi.zero_apply, measurable_const]
  have hw (a b : Fin (n+2)) : Measurable (fun p : G => W (p.2 a-p.2 b)) :=
    hW.comp (((measurable_pi_apply a).comp measurable_snd).sub
      ((measurable_pi_apply b).comp measurable_snd))
  unfold insertion insertionJet
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro σ _
  exact (((hpre σ c).mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => hw _ _)).add
    (((hs σ 1).sub ((hpre σ c).const_mul _)).mul
      (Finset.measurable_sum _ fun i _ => hw _ _))).add
    (((((hs σ 2).sub ((hs σ 1).const_mul _)).add ((hpre σ c).const_mul _)).div_const _).mul
      (hw _ _))

public theorem insertion_periodic {n : ℕ} {l : ℝ≥0∞} {F : ℕ → (Fin n → Plane) → ℝ}
    (hF : ∀ c, IsPeriodicTest l (F c)) (W : Plane → ℝ) (c : ℕ) :
    IsPeriodicTest l (insertion (periodize l W) F c) := by
  intro β hβ X
  have hw (a b : Fin (n+2)) : periodize l W ((X+β) a - (X+β) b) =
      periodize l W (X a - X b) := by
    rw [Pi.add_apply, Pi.add_apply, show X a + β a - (X b + β b) =
      X a - X b + (β a - β b) by abel]
    exact WeightAux.periodize_add_lattice _ _ _ (by
      obtain ⟨m,hm⟩ := hβ a
      obtain ⟨k,hk⟩ := hβ b
      refine ⟨m-k,?_⟩
      rw [← hm, ← hk]
      ext i
      change l.toReal * ((m i - k i : ℤ) : ℝ) = l.toReal * (m i : ℝ) - l.toReal * (k i : ℝ)
      rw [Int.cast_sub, mul_sub])
  have he (σ : Equiv.Perm (Fin (n+2))) : firstPositions ((X+β) ∘ σ) =
      firstPositions (X ∘ σ) + firstPositions (β ∘ σ) := rfl
  have hp (σ : Equiv.Perm (Fin (n+2))) (b : ℕ) :
      F b (firstPositions ((X+β) ∘ σ)) = F b (firstPositions (X ∘ σ)) := by
    rw [he]
    exact hF b (firstPositions (β ∘ σ)) (fun j => hβ (σ (Fin.castAdd 2 j))) _
  unfold insertion insertionJet
  simp only [hw, ite_apply, Pi.zero_apply, hp]

@[expose] public noncomputable def insertionConstant (n : ℕ) : ℝ :=
  (Nat.factorial (n+2) : ℝ)⁻¹ * Fintype.card (Equiv.Perm (Fin (n+2))) *
    ((n:ℝ)^2 + (1+n)*n + (1 + (2*n+1) + n*(n+1))/2)

public theorem insertionConstant_nonneg (n : ℕ) : 0 ≤ insertionConstant n := by
  unfold insertionConstant
  positivity

private theorem abs_insertion_of_pair_bound {n : ℕ} (X : Fin (n+2) → Plane)
    {W : Plane → ℝ} {F : ℕ → (Fin n → Plane) → ℝ} {c : ℕ} {B A : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hF : ∀ b Y, |F b Y| ≤ B)
    (hW : ∀ i j, i ≠ j → |W (X i - X j)| ≤ A) :
    |insertion W F c X| ≤ insertionConstant n * B * A := by
  let w (a b : Fin (n+2)) := W (X a-X b)
  let T (k : ℕ) (Y : Fin n → Plane) := (if k ≤ c then F (c-k) else 0) Y
  have hT (k : ℕ) (Y : Fin n → Plane) : |T k Y| ≤ B := by
    by_cases h : k ≤ c
    · simpa only [T, ite_eq_left h] using hF (c-k) Y
    · simpa only [T, ite_eq_right h, Pi.zero_apply, abs_zero] using hB
  have h₁ (Y : Fin n → Plane) : |T 1 Y - n * F c Y| ≤ (1+n)*B := by
    calc
      _ ≤ |T 1 Y| + |n * F c Y| := abs_sub _ _
      _ ≤ B + n*B := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        gcongr
        · exact hT 1 Y
        · exact hF c Y
      _ = _ := by ring
  have h₂ (Y : Fin n → Plane) :
      |(T 2 Y - (2*n+1)*T 1 Y + n*(n+1)*F c Y)/2| ≤
        (1+ (2*n+1) + n*(n+1))/2 * B := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ |T 2 Y| + |(2*n+1)*T 1 Y| + |(n*(n+1))*F c Y| :=
        (abs_add_le ..).trans (add_le_add (abs_sub ..) le_rfl)
      _ ≤ B + (2*n+1)*B + n*(n+1)*B := by
        simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2*(n:ℝ)+1)),
          abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)), abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
        gcongr
        · exact hT 2 Y
        · exact hT 1 Y
        · exact hF c Y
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

public theorem insertion_sup {n : ℕ} {W : Plane → ℝ} {F : ℕ → (Fin n → Plane) → ℝ}
    {c : ℕ} {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hF : ∀ b Y, |F b Y| ≤ B)
    (hW : ∀ x, |W x| ≤ A) (X : Fin (n+2) → Plane) :
    |insertion W F c X| ≤ insertionConstant n * B * A :=
  abs_insertion_of_pair_bound X hB hA hF fun _ _ _ => hW _

public theorem transfer_insertion_bound {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 1 ≤ r) (hrt : r < t) (hgap : t ≤ r+1) {n : ℕ}
    {W : Plane → ℝ} (hWm : Measurable W) {F : ℕ → (Fin n → Plane) → ℝ}
    (hFm : ∀ b, Measurable (F b)) (c : ℕ) {B A u : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hu : 0 ≤ u) (hF : ∀ b Y, |F b Y| ≤ B) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ A)
    (hmass : ∀ x, (∫⁻ y in cell l, ENNReal.ofReal (W (x-y))) ≤ ENNReal.ofReal u)
    (Z : Fin (n+2) → Plane) :
    |freeTransfer l r t (insertion W F c) Z| ≤
      insertionConstant n * B * (n+2)^2 * min A (96*u/(t-r)) := by
  classical
  let V := Fin (n+2) → Plane
  let κ := transferKernel l (n+2)
  have hκ : IsMarkovKernel κ := transferKernel_markov (zero_lt_one.trans_le hl) hlt _
  let μ := κ ((r,t),Z)
  have : IsProbabilityMeasure μ := hκ.isProbabilityMeasure ((r,t),Z)
  let Q (Y : V) := ∑ i : Fin (n+2), ∑ j ∈ Finset.univ.erase i, W (Y i - Y j)
  let g := insertion W F c
  have hparam := measurable_insertion_param (A := Unit) hWm
    (F := fun _ => F) (fun b => (hFm b).comp measurable_snd) c
  have hg := hparam.comp (f := fun Y : V => ((), Y)) measurable_prodMk_left
  change Measurable g at hg
  have hQ (X : V) : 0 ≤ Q X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hW _).1
  have hX (X : V) : |g X| ≤ insertionConstant n * B * Q X := by
    refine abs_insertion_of_pair_bound X hB (hQ X) hF fun i j hij => ?_
    rw [abs_of_nonneg (hW _).1]
    exact (Finset.single_le_sum (f := fun j => W (X i - X j)) (fun _ _ => (hW _).1)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)).trans
      (Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.univ.erase a, W (X a-X b))
        (fun _ _ => Finset.sum_nonneg fun _ _ => (hW _).1) (Finset.mem_univ i))
  have hm (i j : Fin (n+2)) : Measurable (fun Y : V => ENNReal.ofReal (W (Y i-Y j))) :=
    (hWm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).ennreal_ofReal
  let P := min A (96*u/(t-r))
  have hP : 0 ≤ P := le_min hA (by positivity)
  have hpair (i j : Fin (n+2)) (hij : i ≠ j) :
      (∫⁻ Y, ENNReal.ofReal (W (Y i-Y j)) ∂μ) ≤ ENNReal.ofReal P := by
    rw [ENNReal.ofReal_min]
    apply le_min
    · exact (lintegral_mono (μ := μ) fun (Y : V) => ENNReal.ofReal_le_ofReal
        (hW (Y i-Y j)).2).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    · exact lintegral_transfer_pair hl hlt hr hrt hgap Z hij hWm hmass
  have hQint : (∫⁻ Y, ENNReal.ofReal (Q Y) ∂μ) ≤ ENNReal.ofReal ((n+2)^2 * P) := by
    simp only [Q, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => (hW _).1), ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => (hW _).1)]
    rw [lintegral_finsetSum _ (fun _ _ => Finset.measurable_sum _ fun _ _ => hm _ _)]
    calc
      _ = ∑ i : Fin (n+2), ∑ j ∈ Finset.univ.erase i,
          ∫⁻ Y, ENNReal.ofReal (W (Y i-Y j)) ∂μ := by
        exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun j _ => hm i j
      _ ≤ ∑ _i : Fin (n+2), ∑ _j : Fin (n+2), ENNReal.ofReal P := by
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
  have hC : 0 ≤ insertionConstant n * B := mul_nonneg (insertionConstant_nonneg _) hB
  have hqm : Measurable (fun Y => ENNReal.ofReal (Q Y)) :=
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      hWm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).ennreal_ofReal
  have hi : ‖∫ Y, g Y ∂μ‖ₑ ≤ ENNReal.ofReal (insertionConstant n * B * (n+2)^2 * P) := calc
    _ ≤ ∫⁻ Y, ‖g Y‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ Y, ENNReal.ofReal (insertionConstant n * B) * ENNReal.ofReal (Q Y) ∂μ :=
      lintegral_mono fun Y => by
        rw [← ENNReal.ofReal_mul hC, ← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (hX Y)
    _ ≤ _ := by
      rw [lintegral_const_mul _ hqm, mul_assoc, ENNReal.ofReal_mul hC]
      exact mul_le_mul_right hQint _
  rw [← ofReal_norm] at hi
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hi

end KPZ.Trial
