module

public import YMFlow.M2.Proofs.OnEvent.EvFin

/-!
# OnEvent: the formal averages in the norm of the event (09:249-257, 09:344-356)

The differences of (e.polynomials) for the orders `i - 1` and `i` are the terms `s^i⟨f⟩_i`; so l.polynomials bounds the
formal averages of the orders `i ≤ 2u + 1` in every norm on the event by a small power of `β_m`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory ProbabilityTheory Finset YMFlow YMFlow.M2 YMFlow.Lib.Poly
open scoped ENNReal

/-- A term of a finite expansion from the remainders `A - Σ_{j ≤ i} s^j a_j`. -/
theorem abs_term_le {s A : ℝ} (hs : 0 < s) (a : ℕ → ℝ) {n i : ℕ} (hi : i ≤ n) :
    |a i| ≤ |A| + ∑ j ∈ range (n + 1), (if i ≤ j + 1 then (s ^ i)⁻¹ else 0) *
      |A - ∑ l ∈ range (j + 1), s ^ l * a l| := by
  set Φ : ℕ → ℝ := fun j => A - ∑ l ∈ range (j + 1), s ^ l * a l with hΦ
  have hn : ∀ j ∈ range (n + 1), 0 ≤ (if i ≤ j + 1 then (s ^ i)⁻¹ else 0) * |Φ j| := fun j _ => by
    split_ifs <;> positivity
  rcases i with _ | i
  · have h0 : a 0 = A - Φ 0 := by simp [hΦ]
    have h1 := Finset.single_le_sum hn (mem_range.2 (Nat.succ_pos n))
    simp only [Nat.zero_le, if_true, pow_zero, inv_one, one_mul] at h1 ⊢
    rw [h0]
    exact (abs_sub _ _).trans (add_le_add le_rfl h1)
  · have hsi : 0 < s ^ (i + 1) := pow_pos hs _
    have h0 : a (i + 1) = (s ^ (i + 1))⁻¹ * (Φ i - Φ (i + 1)) := by
      rw [eq_inv_mul_iff_mul_eq₀ hsi.ne']
      simp only [hΦ]
      rw [Finset.sum_range_succ _ (i + 1)]; ring
    have h2 := Finset.add_le_sum (s := range (n + 1)) hn (mem_range.2 (by omega : i < n + 1))
      (mem_range.2 (by omega : i + 1 < n + 1)) (Nat.ne_of_lt (Nat.lt_succ_self i))
    rw [if_pos le_rfl, if_pos (by omega)] at h2
    rw [h0, abs_mul, abs_of_pos (inv_pos.2 hsi)]
    calc _ ≤ (s ^ (i + 1))⁻¹ * (|Φ i| + |Φ (i + 1)|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_pos.2 hsi).le
      _ ≤ _ := by rw [mul_add]; exact h2.trans (le_add_of_nonneg_left (abs_nonneg _))

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The formal averages in terms of the functions of l.polynomials. -/
theorem abs_formal_le (S : EventSetting F m hm1 c₁ χ₀ D) (Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ)
    (J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ)
    (Y : ℕ → Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (R : Field (Torus (F.side m)) (Lie N) → ℝ) (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ)
    (V : F.Coarse m) {n i : ℕ} (hi : i ≤ n) :
    |formalAvgT Γ J Y (localEval f) i (S.Bfld V)| ≤ |S.avg (localEval f) V| +
      |gaussCovT Γ (fun Z => localEval f (applyJT J (S.Bfld V) + Z) (S.Bfld V)) (fun Z => R (applyJT J (S.Bfld V) + Z))| +
      ∑ j ∈ range (n + 1), (if i ≤ j + 1 then (S.s ^ i)⁻¹ else 0) * |PhiS S Γ J Y R j f V| := by
  have h := abs_term_le (A := S.avg (localEval f) V + gaussCovT Γ (fun Z => localEval f (applyJT J (S.Bfld V) + Z)
    (S.Bfld V)) (fun Z => R (applyJT J (S.Bfld V) + Z))) (YMFlow.Lib.Graphs.s_pos S)
    (fun j => formalAvgT Γ J Y (localEval f) j (S.Bfld V)) hi
  refine h.trans (add_le_add (abs_add_le _ _) (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)))
  unfold PhiS
  congr 2
  ring

/-- The weights of the functions of l.polynomials in the formal averages of the orders `i ≤ 2u + 1`. -/
theorem weight_le {β s u η C : ℝ} (hβ : 1 ≤ β) (hs : s = β ^ (-(1 / 2 : ℝ))) (hC : 0 ≤ C) {i j : ℕ}
    (hi : (i : ℝ) ≤ 2 * u + 1) :
    (if i ≤ j + 1 then (s ^ i)⁻¹ else 0) * (C * β ^ (-min (u + 1 / 2) (((j : ℝ) + 1) / 2) + η)) ≤ C * β ^ η := by
  have hβ0 : 0 < β := by linarith
  have hX : 0 ≤ β ^ η := Real.rpow_nonneg hβ0.le _
  split_ifs with h
  · have h1 : (i : ℝ) ≤ j + 1 := by exact_mod_cast h
    have e : (s ^ i)⁻¹ = β ^ ((i : ℝ) / 2) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le, ← Real.rpow_neg hβ0.le]; congr 1; ring
    rw [e, mul_left_comm, ← Real.rpow_add hβ0]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ ?_) hC
    have : (i : ℝ) / 2 ≤ min (u + 1 / 2) (((j : ℝ) + 1) / 2) := le_min (by linarith) (by linarith)
    linarith
  · rw [zero_mul]; positivity

/-- **The formal averages of a finite family of polynomials are bounded by one function**, whose norms are bounded by a
small power. -/
theorem formal_dom {X ι : Type} [MeasurableSpace X] {P : Measure X} {𝒰 : Set X} (h𝒰 : MeasurableSet 𝒰)
    (h0 : P 𝒰 ≠ 0) (hT : P 𝒰 ≠ ∞) {r : ℝ} (hr : 1 ≤ r) (I : Finset ι) (n : ℕ) {Φ : ι → ℕ → X → ℝ} {C : ℕ → ℝ}
    (hC : ∀ j, 0 ≤ C j) {β s u η Q : ℝ} (hβ : 1 ≤ β) (hs : s = β ^ (-(1 / 2 : ℝ))) (hn : (n : ℝ) ≤ 2 * u + 1) (hQ : 0 ≤ Q)
    (hm : ∀ t ∈ I, ∀ j ≤ n, AEMeasurable (Φ t j) (P.restrict 𝒰))
    (hΦ : ∀ t ∈ I, ∀ j ≤ n, normPU P 𝒰 r (Φ t j) ≤
      ENNReal.ofReal (C j * β ^ (-min (u + 1 / 2) (((j : ℝ) + 1) / 2) + η))) :
    ∃ T : X → ℝ, AEMeasurable T (P.restrict 𝒰) ∧ (∀ V, ∀ t ∈ I, ∀ i ≤ n,
      Q * ∑ j ∈ range (n + 1), (if i ≤ j + 1 then (s ^ i)⁻¹ else 0) * |Φ t j V| ≤ |T V|) ∧
      normPU P 𝒰 r T ≤ ENNReal.ofReal ((I.card * (n + 1) * (Q * ∑ j ∈ range (n + 1), C j)) * β ^ η) := by
  have hβ0 : 0 < β := by linarith
  have hs0 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos hβ0 _
  set w : ℕ → ℕ → ℝ := fun i j => if i ≤ j + 1 then (s ^ i)⁻¹ else 0 with hw
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => by simp only [hw]; split_ifs <;> positivity
  set A := I ×ˢ (range (n + 1) ×ˢ range (n + 1)) with hA
  have hAm : ∀ x ∈ A, x.1 ∈ I ∧ x.2.1 ≤ n ∧ x.2.2 ≤ n := fun x hx => by
    simp only [hA, mem_product, mem_range] at hx; exact ⟨hx.1, by omega, by omega⟩
  have hnn : ∀ V, 0 ≤ ∑ x ∈ A, Q * w x.2.1 x.2.2 * |Φ x.1 x.2.2 V| := fun V =>
    Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg hQ (hw0 _ _)) (abs_nonneg _)
  refine ⟨fun V => ∑ x ∈ A, Q * w x.2.1 x.2.2 * |Φ x.1 x.2.2 V|, ?_, fun V t ht i hi => ?_, ?_⟩
  · exact Finset.aemeasurable_fun_sum A fun x hx => ((hm _ (hAm x hx).1 _ (hAm x hx).2.2).norm).const_mul _
  · rw [abs_of_nonneg (hnn V), hA, Finset.sum_product]
    refine le_trans ?_ (Finset.single_le_sum (f := fun t => ∑ y ∈ range (n + 1) ×ˢ range (n + 1),
      Q * w y.1 y.2 * |Φ t y.2 V|) (fun t _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg hQ (hw0 _ _)) (abs_nonneg _)) ht)
    rw [Finset.sum_product]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => ∑ j ∈ range (n + 1), Q * w i j * |Φ t j V|)
      (fun i _ => Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg hQ (hw0 _ _)) (abs_nonneg _))
      (mem_range.2 (Nat.lt_succ_of_le hi)))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · refine (normPU_dom h𝒰 h0 hT hr A (Φ := fun x => Φ x.1 x.2.2) (k := fun x => Q * w x.2.1 x.2.2)
      (b := fun x => C x.2.2 * β ^ (-min (u + 1 / 2) (((x.2.2 : ℝ) + 1) / 2) + η)) (A := 0) le_rfl
      (fun x _ => mul_nonneg hQ (hw0 _ _)) (fun x _ => mul_nonneg (hC _) (Real.rpow_nonneg hβ0.le _))
      (fun x hx => hm _ (hAm x hx).1 _ (hAm x hx).2.2) (fun x hx => hΦ _ (hAm x hx).1 _ (hAm x hx).2.2)
      fun V _ => by rw [abs_of_nonneg (hnn V), zero_add]).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [zero_add]
    have h1 : ∀ x ∈ A, Q * w x.2.1 x.2.2 * (C x.2.2 * β ^ (-min (u + 1 / 2) (((x.2.2 : ℝ) + 1) / 2) + η)) ≤
        Q * (C x.2.2 * β ^ η) := fun x hx => by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (weight_le hβ hs (hC _) ?_) hQ
      have : (x.2.1 : ℝ) ≤ n := by exact_mod_cast (hAm x hx).2.1
      linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [hA, Finset.sum_product]
    simp only [Finset.sum_product, Finset.sum_const, card_range, nsmul_eq_mul]
    push_cast
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring

/-- The sum of the errors. -/
theorem ev_sum (n : ℕ) {u η ε₁ κ M Q t : ℝ} (hu : 1 / 2 ≤ u) (hη : 0 < η) (hη8 : 8 * η ≤ ε₁) (hκ : 1 ≤ κ) (hM : 0 ≤ M)
    (hQ : 0 ≤ Q) (ht : 0 ≤ t) {Co Cp : ℝ} (hCo : 0 ≤ Co) (hCp : 0 ≤ Cp) : ∃ C : ℝ, 0 ≤ C ∧ ∀ β s a E δ : ℝ, 1 ≤ β →
      s = β ^ (-(1 / 2 : ℝ)) → 1 ≤ a → a ≤ κ * β ^ η → 0 ≤ E → E ≤ κ * β ^ η * s ^ (n + 1) → 0 ≤ δ →
      δ ≤ κ * β ^ (-u + η) →
      (errA n s 1 E δ + facA n 1 * β ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2)) / 2) * (a + t * β ^ η) ^ 4 +
        facA n 1 / (2 * β ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2))) *
          ((M * β ^ 3) ^ 3 * (Co * β ^ (-(min (u + 1 / 2) (((n : ℝ) + 1) / 2) + 9))) +
            8 * (Q * (Cp * β ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + η)))) ^ 2 ≤
      C * β ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + ε₁) := by
  obtain ⟨Ca, hCa0, hCa⟩ := asym_main n hu hη hκ
  have hf := facA_nonneg n 1
  refine ⟨(Ca + facA n 1 / 2) * (κ + t) ^ 4 + facA n 1 / 2 * (M ^ 3 * Co + 8 * (Q * Cp)) ^ 2,
    by positivity, fun β s a E δ hβ hs ha1 ha hE0 hE hδ0 hδ => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hX1 : 1 ≤ β ^ η := Real.one_le_rpow hβ hη.le
  have hA : errA n s 1 E δ ≤ Ca * β ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + 4 * η) :=
    hCa β hβ s 1 E δ hs le_rfl (one_le_mul_of_one_le_of_one_le hκ hX1) hE0 hE hδ0 hδ
  generalize min (u + 1 / 2) (((n : ℝ) + 1) / 2) = v at hA ⊢
  set X := β ^ η with hX
  set w := β ^ (-v) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hβ0 _
  have e1 : β ^ (-v + 4 * η) = w * X ^ 4 := by
    rw [Real.rpow_add hβ0, hX, ← Real.rpow_natCast (β ^ η) 4, ← Real.rpow_mul hβ0.le]
    congr 2; push_cast; ring
  have e2 : β ^ (-v + η) = w * X := Real.rpow_add hβ0 _ _
  have e3 : (β ^ 3) ^ 3 * β ^ (-(v + 9)) = w := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hβ0]; congr 1; push_cast; ring
  have e4 : w * X ^ 8 ≤ β ^ (-v + ε₁) := by
    rw [hw, hX, ← Real.rpow_natCast (β ^ η) 8, ← Real.rpow_mul hβ0.le, ← Real.rpow_add hβ0]
    exact Real.rpow_le_rpow_of_exponent_le hβ (by push_cast; linarith)
  have h48 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
  have h28 : X ^ 2 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
  have i1 : errA n s 1 E δ + facA n 1 * w / 2 ≤ (Ca + facA n 1 / 2) * (w * X ^ 4) := by
    have h1 : w ≤ w * X ^ 4 := le_mul_of_one_le_right hw0.le (one_le_pow₀ hX1)
    rw [e1] at hA
    calc _ ≤ Ca * (w * X ^ 4) + facA n 1 / 2 * (w * X ^ 4) := by
          refine add_le_add hA ?_
          rw [mul_div_right_comm]; gcongr
      _ = _ := by ring
  have i2 : (a + t * X) ^ 4 ≤ (κ + t) ^ 4 * X ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  have i3 : (M * β ^ 3) ^ 3 * (Co * β ^ (-(v + 9))) + 8 * (Q * (Cp * β ^ (-v + η))) ≤
      (M ^ 3 * Co + 8 * (Q * Cp)) * (w * X) := by
    have h1 : w ≤ w * X := le_mul_of_one_le_right hw0.le hX1
    calc _ = M ^ 3 * Co * ((β ^ 3) ^ 3 * β ^ (-(v + 9))) + 8 * (Q * Cp) * β ^ (-v + η) := by ring
      _ = M ^ 3 * Co * w + 8 * (Q * Cp) * (w * X) := by rw [e3, e2]
      _ ≤ M ^ 3 * Co * (w * X) + 8 * (Q * Cp) * (w * X) := by gcongr
      _ = _ := by ring
  calc _ ≤ (Ca + facA n 1 / 2) * (w * X ^ 4) * ((κ + t) ^ 4 * X ^ 4) +
        facA n 1 / (2 * w) * ((M ^ 3 * Co + 8 * (Q * Cp)) * (w * X)) ^ 2 := by
        refine add_le_add (mul_le_mul i1 i2 (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) i3 2) (by positivity))
    _ = (Ca + facA n 1 / 2) * (κ + t) ^ 4 * (w * X ^ 8) + facA n 1 / 2 * (M ^ 3 * Co + 8 * (Q * Cp)) ^ 2 * (w * X ^ 2) := by
        field_simp
    _ ≤ (Ca + facA n 1 / 2) * (κ + t) ^ 4 * (w * X ^ 8) + facA n 1 / 2 * (M ^ 3 * Co + 8 * (Q * Cp)) ^ 2 * (w * X ^ 8) := by
        gcongr
    _ = ((Ca + facA n 1 / 2) * (κ + t) ^ 4 + facA n 1 / 2 * (M ^ 3 * Co + 8 * (Q * Cp)) ^ 2) * (w * X ^ 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e4 (by positivity)

end YMFlow.M2.Proofs.OnEvent
