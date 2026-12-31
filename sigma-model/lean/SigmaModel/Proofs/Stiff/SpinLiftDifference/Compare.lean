module

public import SigmaModel.Proofs.Stiff.SpinLiftDifference.InnerJets

/-!
# The telescoping of one term of the chain rule, and the weights of a block

`SpinLiftDifference` (P2:L2684–2691). One term of the chain rule at two states is split into the
change of the inner derivatives, the change between states which agree near the label, and the
change along a short arc. The weights of the blocks give the decay in the distance to the changed
set, and their sum over the labels is bounded.
-/

@[expose] public section

namespace SigmaModel.SpinLiftDifference

open SigmaModel.Compact SigmaModel.Stiff

/-- A sum over labellings of multilinear maps at two families of arguments. -/
theorem sum_compare {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {k : ℕ}
    (A₁ Am A₀ : (Fin k → ι) → ContinuousMultilinearMap ℝ (fun _ : Fin k => V) ℝ)
    (a₁ a₀ : Fin k → ι → V) (b : Fin k → ι → ℝ) {X β γ δ : ℝ} (hX : 0 ≤ X)
    (hγ : 0 ≤ γ) (hb : ∀ t x, 0 ≤ b t x) (ha₁ : ∀ t x, ‖a₁ t x‖ ≤ b t x)
    (ha₀ : ∀ t x, ‖a₀ t x‖ ≤ b t x) (hd : ∀ t x, ‖a₁ t x - a₀ t x‖ ≤ δ * b t x)
    (hA : ∀ J w, |A₁ J w| ≤ X * ∏ t, ‖w t‖)
    (hB : ∀ J : Fin k → ι, |A₁ J (fun t => a₀ t (J t)) - Am J (fun t => a₀ t (J t))| ≤
      β * ∏ t, b t (J t))
    (hC : ∀ J w, |Am J w - A₀ J w| ≤ γ * ∏ t, ‖w t‖) :
    |(∑ J : Fin k → ι, A₁ J fun t => a₁ t (J t)) - ∑ J : Fin k → ι, A₀ J fun t => a₀ t (J t)| ≤
      (X * k * δ + β + γ) * ∏ t, ∑ x, b t x := by
  rw [Fintype.prod_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  have hP : 0 ≤ ∏ t, b t (J t) := Finset.prod_nonneg fun t _ => hb _ _
  have h1 : |A₁ J (fun t => a₁ t (J t)) - A₁ J (fun t => a₀ t (J t))| ≤
      X * k * δ * ∏ t, b t (J t) := by
    have h := MultilinearMap.norm_image_sub_le_of_bound' (A₁ J).toMultilinearMap hX
      (fun w => (Real.norm_eq_abs _).trans_le (hA J w)) (fun t => a₁ t (J t))
      (fun t => a₀ t (J t))
    refine (Real.norm_eq_abs _).symm.trans_le (h.trans ?_)
    have hterm (i : Fin k) : (∏ j, if j = i then ‖a₁ i (J i) - a₀ i (J i)‖
        else max ‖a₁ j (J j)‖ ‖a₀ j (J j)‖) ≤ δ * ∏ t, b t (J t) := by
      have hle : (∏ j, if j = i then ‖a₁ i (J i) - a₀ i (J i)‖
            else max ‖a₁ j (J j)‖ ‖a₀ j (J j)‖) ≤
          ∏ j, (if j = i then δ else 1) * b j (J j) := by
        refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
        · split
          · exact norm_nonneg _
          · exact le_max_of_le_left (norm_nonneg _)
        · split
          · rename_i h
            subst h
            exact hd _ _
          · rw [one_mul]
            exact max_le (ha₁ _ _) (ha₀ _ _)
      refine hle.trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun _ => δ,
        ite_eq_left (Finset.mem_univ i)]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) hX).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 : |Am J (fun t => a₀ t (J t)) - A₀ J (fun t => a₀ t (J t))| ≤ γ * ∏ t, b t (J t) :=
    (hC J _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => ha₀ _ _) hγ)
  have htri := abs_sub_le (A₁ J fun t => a₁ t (J t)) (A₁ J fun t => a₀ t (J t))
    (A₀ J fun t => a₀ t (J t))
  have htri' := abs_sub_le (A₁ J fun t => a₀ t (J t)) (Am J fun t => a₀ t (J t))
    (A₀ J fun t => a₀ t (J t))
  rw [add_mul, add_mul]
  linarith [hB J]

variable {g : Grid} {d m n : ℕ} (I : Fin m → g.X ⊕ g.Y)

theorem near_nonneg (e : Fin n → Fin m) (x : g.X) : 0 ≤ near I e x :=
  Finset.sum_nonneg fun i _ => by
    cases I (e i) with
    | inl _ => exact le_rfl
    | inr Y => exact Nat.cast_nonneg _

theorem siteDist_le_near (e : Fin n → Fin m) (x : g.X) (k : Fin n) {Y : g.Y}
    (h : I (e k) = .inr Y) : (siteDist (g.index x) Y : ℝ) ≤ near I e x := by
  have h1 := Finset.single_le_sum (s := Finset.univ) (a := k)
    (f := fun i => (I (e i)).elim (fun _ => (0 : ℝ)) fun Y => (siteDist (g.index x) Y : ℝ))
    (fun i _ => by
      cases I (e i) with
      | inl _ => exact le_rfl
      | inr Y => exact Nat.cast_nonneg _) (Finset.mem_univ _)
  simp only [h, Sum.elim_inr] at h1
  exact h1

theorem blockWeight_mono (e : Fin n → Fin m) {σ σ' : ℝ} (h : σ' ≤ σ) (a : g.X ⊕ g.Y) :
    blockWeight I σ e a ≤ blockWeight I σ' e a := by
  unfold blockWeight
  cases a with
  | inl x =>
    simp only [Sum.elim_inl]
    split
    · refine Real.exp_le_exp.mpr ?_
      exact mul_le_mul_of_nonneg_right (neg_le_neg h) (near_nonneg I e x)
    · exact le_rfl
  | inr Y => exact le_rfl

/-- The decay of a block in the distance to the changed set, at a label within a quarter of the
distance. -/
theorem blockWeight_changed (e : Fin n → Fin m) (hn : 1 ≤ n) {ρ κ r : ℝ} (hρ : 0 ≤ ρ)
    (hr : 0 ≤ r) (hκ : κ ≤ ρ * (9/16)) (c : g.Y → ℝ) (Ys : g.Y)
    (hc : ∀ Y, r - siteDist Ys Y ≤ c Y) (hc0 : ∀ Y, 0 ≤ c Y)
    (hnear : ∀ i, (siteDist Ys (blockLabel g (I (e i))) : ℝ) ≤ r / 4) (a : g.X ⊕ g.Y) :
    blockWeight I ρ e a * Real.exp (-ρ * c (blockLabel g a)) ≤
      Real.exp (-κ * r) * blockWeight I (ρ/4) e a := by
  have hb := blockWeight_nonneg I (ρ/4) e a
  have hκr : κ * r ≤ ρ * (9/16) * r := mul_le_mul_of_nonneg_right hκ hr
  have hρr : 0 ≤ ρ * r := mul_nonneg hρ hr
  cases a with
  | inr Y =>
    by_cases h : n = 1 ∧ ∀ i, I (e i) = .inr Y
    swap
    · have h0 : blockWeight I ρ e (.inr Y) = 0 := by
        simp only [blockWeight, Sum.elim_inr, ite_eq_right h]
      rw [h0, zero_mul]
      exact mul_nonneg (Real.exp_nonneg _) hb
    have h1 (σ : ℝ) : blockWeight I σ e (.inr Y) = 1 := by
      simp only [blockWeight, Sum.elim_inr, ite_eq_left h]
    rw [h1, h1, one_mul, mul_one]
    change Real.exp (-ρ * c Y) ≤ _
    have h2 := hnear ⟨0, by omega⟩
    rw [h.2] at h2
    change (siteDist Ys Y : ℝ) ≤ r / 4 at h2
    have h3 := mul_le_mul_of_nonneg_left (show r * (3/4) ≤ c Y by linarith [hc Y]) hρ
    refine Real.exp_le_exp.mpr ?_
    linarith
  | inl x =>
    by_cases h : ∀ i x', I (e i) = .inl x' → x' = x
    swap
    · have h0 : blockWeight I ρ e (.inl x) = 0 := by
        simp only [blockWeight, Sum.elim_inl, ite_eq_right h]
      rw [h0, zero_mul]
      exact mul_nonneg (Real.exp_nonneg _) hb
    have h1 (σ : ℝ) : blockWeight I σ e (.inl x) = Real.exp (-σ * near I e x) := by
      simp only [blockWeight, Sum.elim_inl, ite_eq_left h]
    rw [h1, h1, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    change -ρ * near I e x + -ρ * c (g.index x) ≤ -κ * r + -(ρ/4) * near I e x
    have hN := near_nonneg I e x
    have key : r * (3/4) ≤ c (g.index x) + near I e x := by
      by_cases hf : ∃ i x', I (e i) = .inl x'
      · obtain ⟨i, x', hI⟩ := hf
        have h2 := hnear i
        rw [hI, h i x' hI] at h2
        change (siteDist Ys (g.index x) : ℝ) ≤ r / 4 at h2
        linarith [hc (g.index x)]
      · push Not at hf
        have h2 := hnear ⟨0, by omega⟩
        cases hI : I (e ⟨0, by omega⟩) with
        | inl x' => exact (hf _ x' hI).elim
        | inr Y0 =>
          rw [hI] at h2
          change (siteDist Ys Y0 : ℝ) ≤ r / 4 at h2
          have h3 := siteDist_le_near I e x _ hI
          have h4 : siteDist Ys (g.index x) ≤ siteDist Ys Y0 + siteDist (g.index x) Y0 := by
            have h5 := Bg.PathGeometry.dist_triangle Ys Y0 (g.index x)
            rwa [Bg.PathGeometry.dist_comm Y0 (g.index x)] at h5
          have h6 : (siteDist Ys (g.index x) : ℝ) ≤
              siteDist Ys Y0 + siteDist (g.index x) Y0 := by exact_mod_cast h4
          linarith [hc (g.index x)]
    have h7 : r * (9/16) ≤ c (g.index x) + near I e x * (3/4) := by
      linarith [hc0 (g.index x)]
    have h12 := mul_le_mul_of_nonneg_left h7 hρ
    linarith

/-- A block which contains the label has a small weight at a far place. -/
theorem blockWeight_far (e : Fin n → Fin m) {ρ κ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hκ : κ ≤ ρ * (3/16)) (Ys : g.Y) (k0 : Fin n)
    (hk0 : blockLabel g (I (e k0)) = Ys) (a : g.X ⊕ g.Y)
    (hfar : r / 4 < siteDist (blockLabel g a) Ys) :
    blockWeight I ρ e a ≤ Real.exp (-κ * r) * blockWeight I (ρ/4) e a := by
  have hb := blockWeight_nonneg I (ρ/4) e a
  have hself : (siteDist Ys Ys : ℝ) = 0 := by
    have : siteDist Ys Ys = 0 := by simp [siteDist]
    exact_mod_cast this
  cases a with
  | inr Y =>
    by_cases h : n = 1 ∧ ∀ i, I (e i) = .inr Y
    swap
    · have h0 : blockWeight I ρ e (.inr Y) = 0 := by
        simp only [blockWeight, Sum.elim_inr, ite_eq_right h]
      rw [h0]
      exact mul_nonneg (Real.exp_nonneg _) hb
    rw [h.2 k0] at hk0
    change Y = Ys at hk0
    change r / 4 < (siteDist Y Ys : ℝ) at hfar
    rw [hk0, hself] at hfar
    exact absurd hfar (by linarith)
  | inl x =>
    by_cases h : ∀ i x', I (e i) = .inl x' → x' = x
    swap
    · have h0 : blockWeight I ρ e (.inl x) = 0 := by
        simp only [blockWeight, Sum.elim_inl, ite_eq_right h]
      rw [h0]
      exact mul_nonneg (Real.exp_nonneg _) hb
    have h1 (σ : ℝ) : blockWeight I σ e (.inl x) = Real.exp (-σ * near I e x) := by
      simp only [blockWeight, Sum.elim_inl, ite_eq_left h]
    rw [h1, h1, ← Real.exp_add, Real.exp_le_exp]
    change r / 4 < (siteDist (g.index x) Ys : ℝ) at hfar
    have hN : r / 4 ≤ near I e x := by
      cases hI : I (e k0) with
      | inl x' =>
        rw [hI, h k0 x' hI] at hk0
        change g.index x = Ys at hk0
        rw [hk0, hself] at hfar
        exact absurd hfar (by linarith)
      | inr Y0 =>
        rw [hI] at hk0
        change Y0 = Ys at hk0
        rw [hk0] at hI
        exact hfar.le.trans (siteDist_le_near I e x k0 hI)
    have h2 := mul_le_mul_of_nonneg_left hN hρ
    have h3 : κ * r ≤ ρ * (3/16) * r := mul_le_mul_of_nonneg_right hκ hr
    linarith

/-- The sum of the weight of a block over all labels. -/
theorem sum_blockWeight (hg : g.Legal) (e : Fin n → Fin m) (hn : 1 ≤ n) {σ S : ℝ}
    (hσ : 0 ≤ σ) (hS : ∀ Y : g.Y, ∑ Y', Real.exp (-σ * siteDist Y Y') ≤ S) :
    ∑ a, blockWeight I σ e a ≤ (g.L + 1 : ℝ)^2 * S + 2 := by
  classical
  have hS0 : 0 ≤ S := by
    have : NeZero g.coarse := g.coarse_pos
    exact (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _).trans (hS 0)
  have hLS : 0 ≤ (g.L + 1 : ℝ)^2 * S := mul_nonneg (sq_nonneg _) hS0
  have hcoarse : ∑ Y, blockWeight I σ e (.inr Y) ≤ 1 := by
    by_cases h : ∃ Y, n = 1 ∧ ∀ i, I (e i) = .inr Y
    · obtain ⟨Y0, hY0⟩ := h
      rw [Finset.sum_eq_single Y0]
      · simp only [blockWeight, Sum.elim_inr]
        split <;> norm_num
      · intro Y _ hY
        have h' : ¬ (n = 1 ∧ ∀ i, I (e i) = .inr Y) := by
          intro h2
          have h3 := h2.2 ⟨0, by omega⟩
          rw [hY0.2] at h3
          exact hY (Sum.inr.inj h3).symm
        simp only [blockWeight, Sum.elim_inr, ite_eq_right h']
      · simp
    · push Not at h
      refine le_of_eq_of_le (Finset.sum_eq_zero fun Y _ => ?_) zero_le_one
      have h' : ¬ (n = 1 ∧ ∀ i, I (e i) = .inr Y) := fun h2 => by
        obtain ⟨i, hi⟩ := h Y h2.1
        exact hi (h2.2 i)
      simp only [blockWeight, Sum.elim_inr, ite_eq_right h']
  have hfine : ∑ x, blockWeight I σ e (.inl x) ≤ (g.L + 1 : ℝ)^2 * S + 1 := by
    by_cases h : ∃ i x0, I (e i) = .inl x0
    · obtain ⟨i, x0, hI⟩ := h
      rw [Finset.sum_eq_single x0]
      · have h1 : blockWeight I σ e (.inl x0) ≤ 1 := by
          simp only [blockWeight, Sum.elim_inl]
          split
          · rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (near_nonneg I e x0)
          · exact zero_le_one
        linarith
      · intro x _ hx
        have h' : ¬ ∀ i x', I (e i) = .inl x' → x' = x := fun h2 => hx (h2 i x0 hI).symm
        simp only [blockWeight, Sum.elim_inl, ite_eq_right h']
      · simp
    · push Not at h
      cases hI : I (e ⟨0, by omega⟩) with
      | inl x0 => exact (h _ x0 hI).elim
      | inr Y0 =>
        have h1 (x : g.X) : blockWeight I σ e (.inl x) ≤
            Real.exp (-σ * siteDist Y0 (g.index x)) := by
          simp only [blockWeight, Sum.elim_inl]
          split
          · rw [Real.exp_le_exp, Bg.PathGeometry.dist_comm]
            exact mul_le_mul_of_nonpos_left (siteDist_le_near I e x _ hI) (by linarith)
          · exact Real.exp_nonneg _
        refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
        refine (ConditionalTaylor.sum_block_le g hg
          (fun Y => Real.exp (-σ * siteDist Y0 Y)) fun _ => Real.exp_nonneg _).trans ?_
        have h2 := mul_le_mul_of_nonneg_left (hS Y0) (sq_nonneg (g.L + 1 : ℝ))
        linarith
  rw [Fintype.sum_sum_type]
  linarith

end SigmaModel.SpinLiftDifference
